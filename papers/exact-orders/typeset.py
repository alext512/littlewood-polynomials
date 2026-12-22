"""Markdown to TeX and optional offline PDF for Littlewood polynomials VIII.
Adapted from the Littlewood papers' CC0 Markdown and TeX typesetter.
With no flags compare the generated TeX. Use --write to regenerate it.
To typeset the PDF use --pdf with Tectonic and cached TeX files.
"""
from pathlib import Path
import argparse, os, re, subprocess
from tempfile import TemporaryDirectory
from hashlib import sha256

PREAMBLE = r"""% Generated from Markdown. Littlewood polynomials VIII, Version 1.
\documentclass[11pt,a4paper]{article}
\usepackage[inner=26mm,outer=26mm,top=27mm,bottom=28mm,headheight=15pt,headsep=13pt]{geometry}
\usepackage{amsmath,amssymb,graphicx,xcolor}
% Give the relation arrow an explicit Unicode value.
\newcommand{\mapbar}{\mathrel{\vcenter{\hbox{\vrule width .04em height .36em}}}\mkern-1.75mu}
\renewcommand{\mapsto}{\mathrel{\special{pdf:code /Span << /ActualText <FEFF21A6> >> BDC}\mapbar\rightarrow\special{pdf:code EMC}}}
\definecolor{ink}{HTML}{152735}
\definecolor{pine}{HTML}{006355}
\definecolor{link}{HTML}{185377}
\definecolor{soft}{HTML}{49606A}
\definecolor{hair}{HTML}{A8C6C1}
\usepackage[unicode,colorlinks,urlcolor=link,linkcolor=pine,bookmarksopen=true,bookmarksopenlevel=1]{hyperref}
\hypersetup{pdftitle={@TITLE@},pdfauthor={OpenAI Codex},
 pdfsubject={Littlewood polynomials VIII, Combinatorial Number Theory, Version 1},pdfdisplaydoctitle=true}
\newcommand{\runningtitle}{@SHORT@}
\makeatletter
\def\@oddhead{\vbox{\hbox to\textwidth{\footnotesize\sffamily\color{soft}%
  \textbf{Alext512's Research Lab}\enspace\textbar\enspace Littlewood polynomials VIII\hfil \runningtitle}%
  \vspace{4pt}{\color{hair}\hrule height .45pt}}}
\let\@evenhead\@oddhead
\def\@oddfoot{\hfil{\small\sffamily\color{soft}\thepage}\hfil}
\let\@evenfoot\@oddfoot
\renewcommand\section{\@startsection{section}{1}{0pt}
  {-3.6ex plus -1ex minus -.3ex}{1.2ex plus .25ex}
  {\normalfont\large\bfseries\color{ink}}}
\def\@seccntformat#1{{\color{pine}\csname the#1\endcsname.}\enspace}
\makeatother
\newcommand{\major}[2]{\clearpage\renewcommand{\runningtitle}{#1}%
  \phantomsection\addcontentsline{toc}{section}{#2}%
  \noindent{\LARGE\bfseries\color{ink}#2\par}\vspace{5pt}%
  {\color{hair}\hrule height .55pt}\nobreak\vspace{2pt}\nobreak}
\newcommand{\minor}[1]{\subsection*{\color{ink}#1}\phantomsection\addcontentsline{toc}{subsection}{#1}}
\newcommand{\topic}[1]{\subsubsection*{\color{pine}#1}}
\newcommand{\guideitem}[3]{\textbf{\color{pine}#1}& \hyperref[#3]{#2} &\pageref{#3}\\}
\newcommand{\headword}[1]{{\bfseries\color{ink}#1}}
\setlength{\parindent}{1.3em}
\setlength{\parskip}{1.2pt plus .6pt}
\setlength{\emergencystretch}{2em}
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
\noindent{\small\sffamily\bfseries\color{pine}LITTLEWOOD POLYNOMIALS\quad VIII\hfill COMBINATORIAL NUMBER THEORY}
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
        text = text.replace("§§", r"\S\S{}").replace("§", r"\S{}")
        text = re.sub(r"\*\*(.+?)\*\*", r"\\headword{\1}", text)
        text = re.sub(r"\*([^*]+?)\*", r"\\emph{\1}", text)
        text = re.sub(r"\x60([^\x60]+)\x60", r"{\\small\\sffamily \1}", text)
        return text
    parts = par.split("$")
    if len(parts) % 2 == 0:
        raise ValueError(f"Unmatched math delimiter: {par}")
    return "".join(prose(s) if i % 2 == 0 else "$" + s + "$"
                   for i, s in enumerate(parts))


GUIDE = r"""\par\addvspace{8pt}
{\color{hair}\hrule height .55pt}
\par\vspace{3pt}
\noindent{\small\sffamily\color{soft}\begin{tabular*}{\linewidth}{@{}l@{\hspace{1em}}l@{\extracolsep{\fill}}r@{}}
 \guideitem{A}{Two tests using one set of residue counts}{part-A}
 \guideitem{B}{Recovering signs and bounding lists}{part-B}
 \guideitem{C}{Prescribed moments and progression partitions}{part-C}
 \guideitem{D}{Power-saving verification at every order}{part-D}
 \guideitem{E}{Local arguments for the two verifiers}{part-E}
 \guideitem{}{Reproducible checks and open questions}{part-end}
\end{tabular*}}
\par\vspace{4pt}{\color{hair}\hrule height .55pt}"""

HEADS = {"A": "A / Residue counts", "B": "B / Recovering signs",
         "C": "C / Prescribed moments", "D": "D / Equal splits",
         "E": "E / Local arguments", "end": "Checks and questions"}


def render(path, short, date):
    parts = re.split(r'\n\s*\n', path.read_text('utf-8').strip())
    title = parts.pop(0).removeprefix("# ")
    credit = parts.pop(0)
    assert 'OpenAI Codex' in credit and date in credit and 'Littlewood polynomials VIII' in credit and 'Version 1' in credit
    doc = [PREAMBLE.replace("@TITLE@", title).replace("@TITLEBLOCK@", title.replace(" of Littlewood",r"\\[1pt]of Littlewood"))
           .replace("@SHORT@", short).replace("@DATE@", date)]
    display, letter = False, ""
    seen = []
    for part in parts:
        if part == '$$':
            display = not display
            doc.append(r'\[' if display else r'\]')
        elif display:
            doc.append(part)
        elif part.startswith('## '):
            header = part[3:]
            if header == "Introduction":
                doc.append(r'\phantomsection\addcontentsline{toc}{section}{Introduction}')
                doc.append(r'\section*{Introduction}')
                continue
            letter = header.split()[1][0] if header.startswith(("Part ", "Appendix ")) else 'end'
            seen.append(letter)
            doc.append(r'\major{' + HEADS[letter] + '}{' + inline(header) + '}'
                       + r'\label{part-' + letter + '}')
        elif part.startswith('### '):
            if part == "### Four results and how to use them":
                doc += [GUIDE, r"\clearpage"]
            if part == "### Following a positive certificate":
                doc.append(r"\clearpage")
            doc.append(r'\minor{' + inline(part[4:]) + "}")
        elif part.startswith('#### '):
            doc.append(r'\topic{' + inline(part[5:]) + "}")
        elif part.startswith('|'):
            rows = part.splitlines()
            assert len(rows)==5 and rows[1]=="|---|---|---|"
            lines = [r'\begin{center}\small\begin{tabular}{@{}lll@{}}\hline']
            for row in rows[:1]+rows[2:]:
                cells = [inline(x.strip()) for x in row[1:-1].split('|')]
                assert len(cells)==3
                lines.append(' & '.join(cells) + r'\\' + (r'\hline' if row==rows[0] else ''))
            lines.append(r'\hline\end{tabular}\end{center}')
            doc.append('\n'.join(lines))
        elif part.startswith('* '):
            doc += [r'\begin{itemize}\setlength{\itemsep}{2pt}']
            for row in part.split('\n'):
                assert row.startswith('* ')
                doc.append(r'\item ' + inline(row[2:]))
            doc += [r'\end{itemize}']
        elif part.startswith('**Abstract.'):
            doc.append(r'\noindent\begin{minipage}{\linewidth}\small ' + inline(part) + r'\end{minipage}\par\vspace{4pt}')
        else:
            assert not part.startswith(('#', '|'))
            doc.append((r'\noindent ' if part.startswith("**") else "") + inline(part))
    assert not display and seen == list(HEADS)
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
    source = Path(__file__).resolve().with_name("exact-orders.md")
    target = source.with_suffix(".tex")
    tex = render(source, "Exact arithmetic criteria", "21 December 2026")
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
