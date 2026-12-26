"""Markdown to TeX and optional offline PDF for Littlewood polynomials XIII.
Adapted from the Littlewood papers' CC0 Markdown and TeX typesetter.
With no flags compare the generated TeX. Use --write to regenerate it.
To typeset the PDF use --pdf with Tectonic and cached TeX files.
"""
from pathlib import Path
import argparse, os, re, subprocess
from tempfile import TemporaryDirectory
from hashlib import sha256

PREAMBLE = r"""% Generated from Markdown. Littlewood polynomials XIII, Version 1, v1.12.0.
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
 pdfsubject={Littlewood polynomials XIII, Combinatorial Number Theory, Version 1, v1.12.0},pdfdisplaydoctitle=true}
\newcommand{\runningtitle}{@SHORT@}
\makeatletter
\def\@oddhead{\vbox{\hbox to\textwidth{\footnotesize\sffamily\color{soft}%
  \textbf{Alext512's Research Lab}\enspace\textbar\enspace Littlewood polynomials XIII\hfil \runningtitle}%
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
\noindent{\small\sffamily\bfseries\color{pine}LITTLEWOOD POLYNOMIALS\quad XIII\hfill COMBINATORIAL NUMBER THEORY}
\par\vspace{7pt}
\noindent\begin{minipage}{\textwidth}\raggedright
  {\fontsize{21}{24}\selectfont\bfseries\color{ink}@TITLEBLOCK@\par}
\end{minipage}
\par\vspace{7pt}
\noindent{\sffamily\color{soft}\textbf{OpenAI Codex}\enspace\textbar\enspace Alext512's Research Lab\hfill Version 1\enspace\textbar\enspace v1.12.0\enspace\textbar\enspace @DATE@}\par
\vspace{5pt}{\color{pine}\hrule height .8pt}\vspace{10pt}
"""

INDEX = r"""\major{Contents}{Contents and reading guide}\label{part-map}
\par\medskip
\noindent An exact cover must contain every feasible length and no others.
A partial table may leave specified entries undecided. The two counts agree
in some exponents, but their proofs and their meanings differ.
\par\bigskip
{\sffamily\small\setlength{\tabcolsep}{6pt}\renewcommand{\arraystretch}{1.26}
\noindent\begin{tabular*}{\linewidth}{@{}l@{\hspace{1em}}l@{\extracolsep{\fill}}r@{}}
 \guidegroup{The counts}
 \guideitem{}{Results, comparison and proof outline}{part-rule}
 \guideitem{A}{Rays for all lengths at one order}{part-A}
 \guideitem{}{The transfer over arbitrary distances}{part-A-s5}
 \guideitem{}{Choosing the steps and counting residues}{part-A-s7}
 \guideitem{B}{A sharp lower bound with prescribed reflection}{part-B}
 \guideitem{}{A nearly maximal derivative at minus one}{part-B-s3}
 \guideitem{}{Detecting a change of residue}{part-B-s10}
 \guideitem{C}{The lower bound without prescribed reflection}{part-C}
 \guideitem{}{Controlling the cubic error}{part-C-s4}
 \noalign{\vspace{8pt}}
 \guidegroup{Restrictions on the description}
 \guideitem{D}{Tables with a fixed number of steps}{part-D}
 \guideitem{}{The two-step lower bound}{part-D-s6}
 \guideitem{}{Optimizing a list of steps}{part-D-s7}
 \guideitem{E}{All orders through a length cutoff}{part-E}
 \guideitem{}{Selecting an order for every cutoff}{part-E-s5}
 \noalign{\vspace{8pt}}
 \guidegroup{Algorithms}
 \guideitem{F}{Computing a partial table}{part-F}
 \guideitem{}{From the product test to an infinite ray}{part-F-s2}
 \guideitem{G}{Subexponential cost by short prime profiles}{part-G}
 \guideitem{}{Optimizing without listing the time cells}{part-G-s4}
 \guideitem{H}{Orders measured in bits of the length}{part-H}
 \guideitem{}{Trading cost against undecided lengths}{thm-H2}
 \noalign{\vspace{8pt}}
 \guideitem{}{Checks, questions and references}{part-end}
\end{tabular*}}
\par\bigskip
\noindent\headword{Two routes.} For exact descriptions at one order,
start with \hyperref[thm-A1]{Theorem~A1} and
\hyperref[thm-B1]{Theorem~B1}. For running times, start with
\hyperref[thm-F1]{Theorem~F1} and \hyperref[thm-G1]{Theorem~G1}.
\hyperref[thm-H1]{Theorem~H1} treats all requests up to a given
multiple of the bit length in one table.
\clearpage\renewcommand{\runningtitle}{Results and comparison}
\phantomsection\label{part-rule}\addcontentsline{toc}{section}{Results and comparison}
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
    t = re.sub(r"\bPart ([A-H])\b(?: §(\d+)| \((\d+[a-z]?)\))?",link,t)
    return t.replace("§§",r"\S\S{}").replace("§",r"\S{}")


def inline(par):
    for name in ('README.md','checks/ordinary.py'):
        link = 'https://github.com/alext512/littlewood-polynomials/blob/v1.12.0/papers/progression-covers/' + name
        par = par.replace(']('+name+')',']('+link+')')

    # Process links and TeX before interpreting Markdown emphasis.
    pat = r"(\[[^\]]+\]\(https?://[^)]+\)|\$[^$\n]+\$|\x60[^\x60]+\x60)"
    seq = []
    for i, t in enumerate(re.split(pat, par)):
        if not i%2:
            desc = prose(t)
            desc = re.sub(r'\b(Theorem|Lemma) ([A-H][1-3])\b(?!\.\*\*)', r'\\hyperref[thm-\2]{\1~\2}', desc)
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
    assert 'OpenAI Codex' in credit and date in credit and 'Littlewood polynomials XIII' in credit and 'Version 1' in credit and 'v1.12.0' in credit
    doc = [PREAMBLE.replace("@TITLE@", title).replace("@TITLEBLOCK@", title.replace(" for Littlewood",r"\\[1pt]for Littlewood"))
           .replace("@SHORT@",short).replace("@DATE@",date)]
    ins, table, letter, seen = False, False, '', []
    new, eq, after = True, [], False
    for line in parts:
        if line == '$$':
            if ins:
                body = '\n'.join(eq)
                # The two indicator conventions both denote a bold numeral.
                for mark in (r'\mathbf1', r'{\bf1}'):
                    body = body.replace(mark, r'\mbox{\bfseries 1}')
                tags = re.findall(r'\\tag\{(\d+[a-z]?)\}',body)
                # amsmath places a display number outside the split.
                body = re.sub(r'(\\tag\{\d+\})(\s*\\end\{split\})', r'\2\1', body)
                body = body.replace(r'\big|', r'\tallbar{}')
                body = '\n'.join(row.rstrip() for row in body.splitlines())
                body = body.replace(r'\left|', r'\mathopen{\vcenter{\hbox{\scalebox{1}[2.6]{$\vert$}}}}')
                body = body.replace(r'\right|', r'\mathclose{\vcenter{\hbox{\scalebox{1}[2.6]{$\vert$}}}}')
                if letter == 'B' and tags == ['10']:
                    term, marker = body.split(r'\tag')
                    rows = term.splitlines()
                    assert len(rows)==3 and rows[1].endswith(r'\quad')
                    body = (r'\begin{gathered}' + rows[0] + rows[1][:-5] + r'\\'
                            + rows[2] + r'\end{gathered}\tag' + marker)
                if letter == 'H' and body.strip().startswith('P=(z-1)^k'):
                    top, bottom = body.splitlines()
                    assert top.endswith(r'\qquad')
                    body = r'\begin{gathered}' + top[:-6] + r'\\' + bottom + r'\end{gathered}'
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
        if table and not line.startswith('|'):
            doc.append(r'\hline\end{tabular}\end{center}')
            table = False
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
                if line == "### 1. Three ways to count":
                    doc.append(INDEX)
                if line == "### References and attribution" or (letter, line.split('.')[0][4:]) in {
                    ("A", "5"), ("A", "9"), ("B", "8"), ("B", "10"),
                    ("C", "3"), ("C", "5"), ("D", "7")
                }:
                    doc.append(r'\clearpage')
                if line == "### 2. Transfer, obstruction and computation":
                    doc.append(r'\phantomsection\label{part-lit}')
                section = re.match(r"### (\d+)\.",line)
                item = inline(line[4:])
                if '$K$' in item:
                    item = item.replace('$K$','K')
                doc.append(r'\minor{'+item+'}')
                if section and letter:
                    doc.append(r'\label{part-'+letter+'-s'+section[1]+'}')
            elif line.startswith('#### '):
                doc.append(r'\topic{'+inline(line[5:])+'}')
            else:
                raise ValueError(line)
            after, new = False, False
            continue
        if line.startswith('|'):
            if not table:
                doc.append(r'\begin{center}\small\renewcommand{\arraystretch}{1.45}\begin{tabular}{@{}p{.309\linewidth}p{.233\linewidth}p{.38\linewidth}@{}}\hline')
                table = True
            if line.startswith('| ---'):
                doc.append(r'\hline')
                continue
            cells = [inline(x.strip()) for x in line[1:-1].split('|')]
            assert len(cells)==3
            if line.startswith('| Allowed representation'):
                cells = [r'{\sffamily\bfseries\color{pine} '+c+'}' for c in cells]
            doc.append(' & '.join(cells) + r'\\')
            continue
        if line.startswith('**Abstract.'):
            doc.append(r'\noindent\begin{minipage}{\linewidth}\small '+inline(line)+r'\end{minipage}\par\vspace{4pt}')
            continue
        theorem = re.match(r'\*\*(?:Theorem|Lemma) ([A-H][1-3])\.\*\*', line)
        if theorem:
            doc.append(r'\par\phantomsection\label{thm-' + theorem[1] + '}')
        prefix = ''
        if line.startswith('* ') or re.match(r'\d+\. ',line):
            number, row = line.split(' ',1)
            bullet = r'\textbullet' if number=='*' else number
            prefix = r'\par\smallskip\hangindent=2em\noindent\makebox[2em][l]{\color{pine}\bfseries '+bullet+'}'
            line = row
        elif new or (after and line.startswith('**')):
            prefix = r'\par ' + (r'\noindent ' if line.startswith('**') else '')
        line = line.replace(r')))\operatorname{poly}', r')))\allowbreak\operatorname{poly}')
        line = line.replace(r'\log n/\log\log n',r'\log n/\allowbreak\log\log n')
        line = line.replace(r'\exp((c+o(1))\sqrt{k\log k/2})',r'\exp((c+o(1))\allowbreak\sqrt{k\log k/2})')
        if line.startswith('This improves $0.10558219'):
            doc.append(r'\par{\rightskip=0pt plus .9em\relax ' + inline(line) + r'\par}')
        else:
            doc.append(prefix+inline(line))
        new, after = False, False
    assert not table and not ins and seen == list('ABCDEFGH')+['end']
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
    source = Path(__file__).resolve().with_name("progression-covers.md")
    target = source.with_suffix(".tex")
    tex = render(source, "Progression covers", "26 December 2026")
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
