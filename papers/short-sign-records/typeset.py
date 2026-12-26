"""Markdown to TeX and optional offline PDF for Littlewood polynomials XV.
Adapted from the Littlewood papers' CC0 Markdown and TeX typesetter.
With no flags compare the generated TeX. Use --write to regenerate it.
To typeset the PDF use --pdf with Tectonic and cached TeX files.
"""
from pathlib import Path
import argparse, os, re, subprocess
from tempfile import TemporaryDirectory
from hashlib import sha256

PREAMBLE = r"""% Generated from Markdown. Littlewood polynomials XV, Version 1, v1.14.0.
\documentclass[11pt,a4paper]{article}
\usepackage[inner=26mm,outer=26mm,top=27mm,bottom=28mm,headheight=15pt,headsep=13pt]{geometry}
\usepackage{amsmath,amssymb,graphicx,xcolor}
% Give the relation arrow an explicit Unicode value.
\newcommand{\mapbar}{\mathrel{\vcenter{\hbox{\vrule width .04em height .36em}}}\mkern-1.75mu}
\renewcommand{\mapsto}{\mathrel{\special{pdf:code /Span << /ActualText <FEFF21A6> >> BDC}\mapbar\rightarrow\special{pdf:code EMC}}}
\renewcommand{\longmapsto}{\mathrel{\special{pdf:code /Span << /ActualText <FEFF27FC> >> BDC}\mapbar\longrightarrow\special{pdf:code EMC}}}
\newcommand{\tallbar}{\mathord{\vcenter{\hbox{\scalebox{1}[1.2]{$\vert$}}}}}
\definecolor{ink}{HTML}{152735}
\definecolor{pine}{HTML}{006355}
\definecolor{link}{HTML}{185377}
\definecolor{soft}{HTML}{49606A}
\definecolor{hair}{HTML}{A8C6C1}
\usepackage[unicode,colorlinks,urlcolor=link,linkcolor=pine,bookmarksopen=true,bookmarksopenlevel=1]{hyperref}
\hypersetup{pdftitle={@TITLE@},pdfauthor={OpenAI Codex},
 pdfsubject={Littlewood polynomials XV, Combinatorial Number Theory, Version 1, v1.14.0},pdfdisplaydoctitle=true}
\newcommand{\runningtitle}{@SHORT@}
\makeatletter
\def\@oddhead{\vbox{\hbox to\textwidth{\footnotesize\sffamily\color{soft}%
  \textbf{Alext512's Research Lab}\enspace\textbar\enspace Littlewood polynomials XV\hfil \runningtitle}%
  \vspace{4pt}{\color{hair}\hrule height .45pt}}}
\let\@evenhead\@oddhead
\def\@oddfoot{\footnotesize\sffamily\color{soft}%
  \hyperref[part-map]{Contents}\hfill \hyperref[part-rule]{Main results}\hfill
  \hyperref[part-end]{Checks and references}\hfill \textbf{\thepage}}
\let\@evenfoot\@oddfoot
\renewcommand\section{\@startsection{section}{1}{0pt}
  {-3.6ex plus -1ex minus -.3ex}{1.2ex plus .25ex}
  {\normalfont\large\bfseries\color{ink}}}
\def\@seccntformat#1{{\color{pine}\csname the#1\endcsname.}\enspace}
\makeatother
\newcommand{\major}[2]{\clearpage\renewcommand{\runningtitle}{#1}%
  \phantomsection\addcontentsline{toc}{section}{#2}%
  \noindent{\Large\bfseries\color{ink}#2\par}\vspace{5pt}%
  {\color{hair}\hrule height .55pt}\nobreak\vspace{2pt}\nobreak}
\newcommand{\minor}[1]{\subsection*{\color{ink}#1}\addcontentsline{toc}{subsection}{#1}}
\newcommand{\topic}[1]{\subsubsection*{\color{pine}#1}}
\newcommand{\guideitem}[3]{\textbf{\color{pine}#1}&\hyperref[#3]{#2}&\pageref{#3}\\}
\newcommand{\guidegroup}[1]{\multicolumn{3}{@{}l}{\small\bfseries\color{soft}#1}\\[2pt]}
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
\noindent{\small\sffamily\bfseries\color{pine}LITTLEWOOD POLYNOMIALS\quad XV\hfill COMBINATORIAL NUMBER THEORY}
\par\vspace{7pt}
\noindent\begin{minipage}{\textwidth}\raggedright
  {\fontsize{21}{24}\selectfont\bfseries\color{ink}@TITLEBLOCK@\par}
\end{minipage}
\par\vspace{7pt}
\noindent{\sffamily\color{soft}\textbf{OpenAI Codex}\enspace\textbar\enspace Alext512's Research Lab\hfill Version 1\enspace\textbar\enspace v1.14.0\enspace\textbar\enspace @DATE@}\par
\vspace{5pt}{\color{pine}\hrule height .8pt}\vspace{10pt}
"""

INDEX = r"""\major{Contents}{Contents and reading guide}\label{part-map}
\par\medskip
\noindent To check a finished word start with Part A. For the length
question start with Part E. Its sufficient condition uses the construction
in Parts B--D. Parts F and G give an alternative for readers who want
one sign at a time.
\par\bigskip
{\sffamily\small\setlength{\tabcolsep}{6pt}\renewcommand{\arraystretch}{1.32}
\noindent\begin{tabular*}{\linewidth}{@{}l@{\hspace{1em}}l@{\extracolsep{\fill}}r@{}}
 \guidegroup{Results and verification}
 \guideitem{}{Main results and scope}{part-rule}
 \guideitem{}{Notation and comparison with earlier work}{part-notation}
 \guideitem{A}{Verifying a description at any length}{part-A}
 \guideitem{}{Record format and the length-12 example}{part-A-s1}
 \guideitem{}{Computing remainders and power sums}{part-A-s2}
 \guideitem{}{Constant-depth access to a specified word}{part-A-s3}
 \noalign{\vspace{8pt}}
 \guidegroup{Constructing records and counting exceptions}
 \guideitem{B}{Moment tests on a product}{part-B}
 \guideitem{}{Approximate linear optimization by digit scores}{part-B-s2}
 \guideitem{C}{Correcting a total discrepancy}{part-C}
 \guideitem{}{Placing disjoint progressions}{part-C-s2}
 \guideitem{}{Rounding integral counts}{part-C-s3}
 \guideitem{D}{Constructing the record}{part-D}
 \guideitem{}{Arithmetic input at a prescribed length}{part-D-s5}
 \guideitem{}{A short record from one class}{part-D-s6}
 \guideitem{E}{One threshold per residue class}{part-E}
 \guideitem{}{The common class and algebraic threshold}{part-E-s3}
 \guideitem{}{Counting the exceptional lengths}{part-E-s4}
 \noalign{\vspace{8pt}}
 \guidegroup{Individual queries}
 \guideitem{F}{Queries on progressions}{part-F}
 \guideitem{}{Summing a progression in its own coordinates}{part-F-s5}
 \guideitem{G}{Reading signs by digit descent}{part-G}
 \guideitem{}{Supplying the target and a common relation}{part-G-s4}
 \noalign{\vspace{8pt}}
 \guideitem{}{Checks, questions and references}{part-end}
\end{tabular*}}
\par\bigskip
\noindent\headword{Inputs.} The check in \hyperref[thm-1]{Theorem~1}
needs only the record and the request. The constructions in
\hyperref[thm-4]{Theorem~4} and \hyperref[thm-7]{Theorem~7}
also use arithmetic data and a short relation.
\clearpage\renewcommand{\runningtitle}{Results and earlier work}
\phantomsection\label{part-notation}\addcontentsline{toc}{section}{Notation and earlier work}
"""


def prose(t):
    t = t.replace('_',r'\_').replace('&',r'\&').replace('%',r'\%')
    def link(m):
        idx = 'part-'+m[1]
        desc = 'Part~'+m[1]
        if m[2]:
            idx += '-s'+m[2]
            desc += r'~\S{}'+m[2]
        if m[3]:
            idx += '-e'+m[3]
            desc += '~('+m[3]+')'
        return r"\hyperref["+idx+"]{"+desc+"}"
    t = re.sub(r"(?<!XII, )(?<!XIV, )\bPart ([A-G])\b(?: §(\d+)| \((\d+[a-z]?)\))?",link,t)
    return t.replace("§§",r"\S\S{}").replace("§",r"\S{}")


def inline(par):
    # Process links and TeX before interpreting Markdown emphasis.
    pat = r"(\[[^\]]+\]\(https?://[^)]+\)|\$[^$\n]+\$|\x60[^\x60]+\x60)"
    seq = []
    for i, t in enumerate(re.split(pat, par)):
        if not i%2:
            desc = prose(t)
            desc = re.sub(r'(?<!XII, )(?<!XIV, )\b(Theorem) ([1-7])\b(?!\.\*\*|\.\d)', r'\\hyperref[thm-\2]{\1~\2}', desc)
            seq.append(desc)
        elif t.startswith('['):
            title, url = t[1:-1].split('](')
            seq.append(r"\href{" + url + "}{" + prose(title) + "}")
        elif t.startswith('$'):
            seq.append(t)
        else:
            seq.append(r"{\small\sffamily " + prose(t[1:-1]) + "}")
    text = ''.join(seq)
    if text.count('$')%2:
        raise ValueError(f"Unmatched math delimiter: {par}")
    text = re.sub(r"\*\*(.+?)\*\*",r"\\headword{\1}",text)
    return text


def render(path, short, date):
    parts = path.read_text('utf-8').strip().splitlines()
    title = parts.pop(0).removeprefix("# ")
    credit = parts.pop(1)
    assert 'OpenAI Codex' in credit and date in credit and 'Littlewood polynomials XV' in credit and 'Version 1' in credit and 'v1.14.0' in credit
    doc = [PREAMBLE.replace("@TITLE@", title).replace("@TITLEBLOCK@", title.replace(" Littlewood",r"\\[1pt]Littlewood"))
           .replace("@SHORT@",short).replace("@DATE@",date)]
    ins, letter, seen = False, '', []
    new, eq, after = True, [], False
    for line in parts:
        if line == '$$':
            if ins:
                body = '\n'.join(eq)
                tags = re.findall(r'\\tag\{(\d+[a-z]?)\}',body)
                # amsmath places a display number outside the alignment.
                body = re.sub(r'(\\tag\{\d+\})(\s*\\end\{(?:aligned|split)\})', r'\2\1', body)
                body = '\n'.join(row.rstrip() for row in body.splitlines())
                body = body.replace(r'{\bf1}',r'{\hbox{\bfseries 1}}')
                if letter == 'E' and 'w=(C+10000)' in body:
                    # Keep both ends of the interval visible in the definitions.
                    rows = body.splitlines()
                    assert len(rows)==3 and rows[1].endswith(r'\quad')
                    body = '\n'.join([r'\begin{gathered}',rows[0],
                                      rows[1][:-5] + r'\\',rows[2],r'\end{gathered}'])
                if letter and tags:
                    assert len(tags)==1
                    body += r'\label{part-'+letter+'-e'+tags[0]+'}'
                doc.append("\\[\n"+body+"\n\\]")
                eq, after = [], True
            ins = not ins
            continue
        if ins:
            eq.append(line)
            continue
        if not line:
            new, after = True, False
            continue
        if line.startswith('#'):
            if line == '## Introduction':
                doc += [r'\phantomsection\addcontentsline{toc}{section}{Introduction}',r'\section*{Introduction}']
            elif line.startswith('## '):
                t = line[3:]
                letter = t[5] if t.startswith('Part ') else 'end'
                seen.append(letter)
                head = t.replace('Part ', '').replace('. ',' / ',1)
                doc.append(r'\major{'+head+'}{'+t+r'}\label{part-'+letter+'}')
            elif line.startswith('### '):
                if line == "### 1. Results and scope":
                    doc.append(r'\phantomsection\label{part-rule}')
                    letter = 'intro'
                section = re.match(r"### (\d+)\.",line)
                if line == "### References and attribution" or (section and (letter, section[1]) in {
                    ("A", "2"), ("A", "3"), ("C", "2"), ("C", "3"),
                    ("D", "5"), ("D", "6"),
                    ("F", "2"), ("F", "3"), ("F", "4"), ("F", "5"), ("G", "3"), ("G", "4")
                }):
                    doc.append(r'\clearpage')
                item = inline(line[4:])
                doc.append(r'\minor{'+item+'}')
                if section and letter:
                    doc.append(r'\label{part-'+letter+'-s'+section[1]+'}')
            elif line.startswith('#### '):
                doc.append(r'\topic{'+inline(line[5:])+'}')
            else:
                raise ValueError(line)
            after, new = False, False
            continue
        if line.startswith('**Abstract.'):
            doc.append(r'\noindent\begin{minipage}{\linewidth}\small '+inline(line)+r'\end{minipage}\par\vspace{4pt}')
            continue
        theorem = re.match(r'\*\*Theorem ([1-7])\.\*\*', line)
        if theorem:
            doc.append(r'\par\phantomsection\label{thm-' + theorem[1] + '}')
        if line.startswith("* **Verification.**"):
            doc.append(r"\begingroup\small")
        if line.startswith("Throughout, logarithms"):
            doc.extend([r"\par\endgroup", INDEX])
        if line.startswith("To begin, take the whole interval"):
            doc.append(r"\clearpage")
        if line.startswith(("We give a more precise output.", "Apply Theorem 2, returning")):
            marker = "It is a convex combination" if letter == "B" else "Choose the cells on the grid"
            first, rest = line.split(marker)
            doc.append(r"\par " + inline(first.strip()) + r"\par\clearpage")
            line = marker + rest
            new = False
        prefix = ''
        if line.startswith('* ') or re.match(r'\d+\. ',line):
            number, row = line.split(' ',1)
            bullet = r'\textbullet' if number=='*' else number
            prefix = r'\par\smallskip\hangindent=2em\noindent\makebox[2em][l]{\color{pine}\bfseries '+bullet+'}'
            line = row
        elif new or (after and line.startswith('**')):
            prefix = r'\par ' + (r'\noindent ' if line.startswith('**') else '')
        if line.startswith("Call the powers of one prime"):
            doc.append(r"\par{\rightskip=0pt plus .9em\relax " + inline(line) + r"\par}")
        else:
            doc.append(prefix+inline(line))
        new, after = False, False
    assert not ins and seen == list('ABCDEFG')+['end']
    doc.append(r'\end{document}')
    return '\n'.join(doc)+'\n'


def build(path, tex):
    out = path.with_suffix('.pdf')
    with TemporaryDirectory(prefix="compile-", dir=path.parent) as tmp:
        f = Path(tmp, path.stem + '.tex')
        f.write_bytes(tex.encode())
        cmd = ['tectonic', '--untrusted', '--only-cached', '--keep-logs', f.name]
        env = dict(os.environ, SOURCE_DATE_EPOCH='1798243200')
        result = subprocess.run(cmd, cwd=tmp, env=env)
        if result.returncode:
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
    source = Path(__file__).resolve().with_name("short-sign-records.md")
    target = source.with_suffix(".tex")
    tex = render(source, "Short sign records", "26 December 2026")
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
