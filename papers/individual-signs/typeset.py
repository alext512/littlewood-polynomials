"""Markdown to TeX and optional offline PDF for Littlewood polynomials VII.
Adapted from the Littlewood papers' CC0 Markdown and TeX typesetter.
With no flags compare the generated TeX. Use --write to regenerate it.
To typeset the PDF use --pdf with Tectonic and cached TeX files.
"""
from pathlib import Path
import argparse, os, re, subprocess
from tempfile import TemporaryDirectory
from hashlib import sha256

PREAMBLE = r"""% Generated from Markdown. Littlewood polynomials VII, Version 1.
\documentclass[11pt,a4paper]{article}
\usepackage[inner=26mm,outer=26mm,top=27mm,bottom=28mm,headheight=15pt,headsep=13pt]{geometry}
\usepackage{amsmath,amssymb,graphicx,xcolor,pict2e}
\definecolor{ink}{HTML}{152735}
\definecolor{pine}{HTML}{006355}
\definecolor{link}{HTML}{185377}
\definecolor{soft}{HTML}{49606A}
\definecolor{hair}{HTML}{A8C6C1}
\usepackage[unicode,colorlinks,urlcolor=link,linkcolor=pine,bookmarksopen=true]{hyperref}
\hypersetup{pdftitle={@TITLE@},pdfauthor={OpenAI Codex},
 pdfsubject={Littlewood polynomials VII, Combinatorial Number Theory, Version 1},pdfdisplaydoctitle=true}
\makeatletter
\def\@oddhead{\vbox{\hbox to\textwidth{\footnotesize\sffamily\color{soft}%
  \textbf{Alext512's Research Lab}\enspace\textbar\enspace Littlewood polynomials VII\hfil @SHORT@}%
  \vspace{4pt}{\color{hair}\hrule height .45pt}}}
\let\@evenhead\@oddhead
\def\@oddfoot{\hfil{\small\sffamily\color{soft}\thepage}\hfil}
\let\@evenfoot\@oddfoot
\renewcommand\section{\@startsection{section}{1}{0pt}
  {-3.6ex plus -1ex minus -.3ex}{1.2ex plus .25ex}
  {\normalfont\large\bfseries\color{ink}}}
\def\@seccntformat#1{{\color{pine}\csname the#1\endcsname.}\enspace}
\makeatother
\newcommand{\othersection}[1]{\section*{#1}\phantomsection\addcontentsline{toc}{section}{#1}}
\newcommand{\headword}[1]{{\bfseries\color{ink}#1}}
\newcommand{\paperfigure}[2]{\par\addvspace{1.15em}\noindent%
  \begin{minipage}{\linewidth}\centering
  #1\par\vspace{5pt}{\small\color{soft}#2\par}\end{minipage}\par\addvspace{1.1em}}
\setlength{\parindent}{1.3em}
\setlength{\parskip}{1.2pt plus .6pt}
\setlength{\emergencystretch}{1.5em}
\setlength{\abovedisplayskip}{8pt plus 2pt minus 3pt}
\setlength{\belowdisplayskip}{8pt plus 2pt minus 3pt}
\clubpenalty=10000
\widowpenalty=10000
\displaywidowpenalty=10000
\raggedbottom
\frenchspacing
\setlength{\arraycolsep}{6pt}
\renewcommand{\arraystretch}{1.13}
\begin{document}
\thispagestyle{plain}
\noindent{\small\sffamily\bfseries\color{pine}LITTLEWOOD POLYNOMIALS\quad VII\hfill COMBINATORIAL NUMBER THEORY}
\par\vspace{7pt}
\noindent\begin{minipage}{\textwidth}\raggedright
  {\fontsize{21}{24}\selectfont\bfseries\color{ink}@TITLEBLOCK@\par}
\end{minipage}
\par\vspace{7pt}
\noindent{\sffamily\color{soft}\textbf{OpenAI Codex}\enspace\textbar\enspace Alext512's Research Lab\hfill Version 1\enspace\textbar\enspace @DATE@}\par
\vspace{5pt}{\color{pine}\hrule height .8pt}\vspace{10pt}
"""

def inline(par):
    # Math is already TeX. Expand only the prose in between.
    def prose(text):
        text = re.sub(r"\[([^\]]+)\]\((https?://[^)]+)\)",
                      lambda m: "\\href{" + m[2] + "}{" + m[1] + "}", text)
        text = text.replace("§§", r"\S\S").replace("§", r"\S")
        text = re.sub(r"\*\*(.+?)\*\*", r"\\headword{\1}", text)
        text = re.sub(r"\*([^*]+?)\*", r"\\emph{\1}", text)
        return text
    parts = par.split("$")
    if len(parts) % 2 == 0:
        raise ValueError(f"Unmatched math delimiter: {par}")
    return "".join(prose(s) if i % 2 == 0 else "$" + s + "$"
                   for i, s in enumerate(parts))


def render(path, short, date):
    parts = re.split(r'\n\s*\n', re.sub(r'(?m)^(\$\$)$', r'\n\1\n', path.read_text('utf-8')).strip())
    title = parts.pop(0).removeprefix("# ")
    credit = parts.pop(0)
    assert 'OpenAI Codex' in credit and date in credit and 'Littlewood polynomials VII' in credit and 'Version 1' in credit
    doc = [PREAMBLE.replace("@TITLE@", title).replace("@TITLEBLOCK@", title.replace(" of high-order",r"\\[1pt]of high-order"))
           .replace("@SHORT@", short).replace("@DATE@", date)]
    display, listing, refs = False, False, False
    for part in parts:
        if part == '$$':
            display = not display
            doc.append(r'\[' if display else r'\]')
        elif display:
            doc.append(part)
        elif part.startswith('## '):
            if part.startswith(("## 15. ", "## 16. ")):
                doc.append(r'\clearpage')
            doc.append(r'\section{' + inline(re.sub(r'^## \d+\. ', '', part)) + "}")
        elif part.startswith('### '):
            doc.append(r'\othersection{' + inline(part[4:]) + "}")
            if part == '### References':
                doc.append(r'\small\begin{list}{}{\setlength{\leftmargin}{1.2em}\setlength{\itemindent}{-1.2em}}')
                refs = True
        elif refs:
            doc.append(r'\item ' + r"{}" + inline(part))
        elif part.startswith('* '):
            doc += [r'\begin{itemize}\setlength{\itemsep}{2pt}']
            for row in part.split('\n'):
                assert row.startswith('* ')
                doc.append(r'\item ' + inline(row[2:]))
            doc += [r'\end{itemize}']
        elif part.startswith('**Abstract.'):
            doc.append(r'\noindent\begin{minipage}{\linewidth}\small ' + inline(part) + r'\end{minipage}\par\vspace{7pt}')
        else:
            doc.append((r'\noindent ' if part.startswith("**") else "") + inline(part))
    assert not display
    if refs:
        doc.append(r'\end{list}')
    doc.append(r'\end{document}')
    tex = '\n\n'.join(doc) + '\n'
    tex = tex.replace('\n\n\\[\n\n', '\n\\[\n').replace('\n\n\\]\n', '\n\\]\n')
    return re.sub(r"\\\]\n\n(?=[a-z])", lambda _: "\\]\n", tex)


def build(path, tex):
    out = path.with_suffix('.pdf')
    with TemporaryDirectory(prefix="compile-", dir=path.parent) as tmp:
        f = Path(tmp, path.stem + '.tex')
        f.write_bytes(tex.encode())
        cmd = ['tectonic', '--untrusted', '--only-cached', '--keep-logs', f.name]
        env = dict(os.environ, SOURCE_DATE_EPOCH='1797811200')
        result = subprocess.run(cmd, cwd=tmp, env=env)
        if result.returncode:
            print('\n'.join(line for line in tex.splitlines() if '\\tag' in line))
            raise SystemExit(result.returncode)
        log = f.with_suffix('.log').read_text('utf-8', errors='replace')
        print('Tectonic returned',result.returncode)
        for line in log.splitlines():
            if any(k in line for k in ('Warning:', 'Overfull', 'Missing character')):
                print(line)
        data = f.with_suffix('.pdf').read_bytes()
    print(path.stem, len(data), sha256(data).hexdigest())
    if not out.exists() or out.read_bytes() != data:
        out.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the .tex file")
    parser.add_argument("--pdf", action="store_true", help="Typeset the PDF from matching TeX")
    args = parser.parse_args()
    source = Path(__file__).resolve().with_name("individual-signs.md")
    target = source.with_suffix(".tex")
    tex = render(source, "Individual signs", "21 December 2026")
    if args.write:
        target.write_bytes(tex.encode())
        print("Generated", target.name)
    elif target.read_bytes() != tex.encode():
        raise SystemExit("TeX has changed. Check the source or run typeset.py --write")
    else:
        print("Matched", target.name)
    if args.pdf:
        build(source, tex)


if __name__ == "__main__":
    main()
