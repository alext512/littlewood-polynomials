"""Markdown to TeX and optional offline PDF for Littlewood polynomials XII.
Adapted from the Littlewood papers' CC0 Markdown and TeX typesetter.
With no flags compare the generated TeX. Use --write to regenerate it.
To typeset the PDF use --pdf with Tectonic and cached TeX files.
"""
from pathlib import Path
import argparse, os, re, subprocess
from tempfile import TemporaryDirectory
from hashlib import sha256

PREAMBLE = r"""% Generated from Markdown. Littlewood polynomials XII, Version 1, v1.11.0.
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
 pdfsubject={Littlewood polynomials XII, Combinatorial Number Theory, Version 1, v1.11.0},pdfdisplaydoctitle=true}
\newcommand{\runningtitle}{@SHORT@}
\makeatletter
\def\@oddhead{\vbox{\hbox to\textwidth{\footnotesize\sffamily\color{soft}%
  \textbf{Alext512's Research Lab}\enspace\textbar\enspace Littlewood polynomials XII\hfil \runningtitle}%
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
\noindent{\small\sffamily\bfseries\color{pine}LITTLEWOOD POLYNOMIALS\quad XII\hfill COMBINATORIAL NUMBER THEORY}
\par\vspace{7pt}
\noindent\begin{minipage}{\textwidth}\raggedright
  {\fontsize{21}{24}\selectfont\bfseries\color{ink}@TITLEBLOCK@\par}
\end{minipage}
\par\vspace{7pt}
\noindent{\sffamily\color{soft}\textbf{OpenAI Codex}\enspace\textbar\enspace Alext512's Research Lab\hfill Version 1\enspace\textbar\enspace v1.11.0\enspace\textbar\enspace @DATE@}\par
\vspace{5pt}{\color{pine}\hrule height .8pt}\vspace{10pt}
"""

INDEX = r"""\major{Contents}{Contents and reading guide}\label{part-map}
\par\medskip
\noindent A common remainder specifies values and derivatives at roots of
unity. Part A asks when signs realize these data. Part B removes one
factor. Parts C--E give a construction and analyze the cost of reading
one sign.
\par\bigskip
{\sffamily\small\setlength{\tabcolsep}{6pt}\renewcommand{\arraystretch}{1.35}
\noindent\begin{tabular*}{\linewidth}{@{}l@{\hspace{1em}}l@{\extracolsep{\fill}}r@{}}
 \guidegroup{Results and comparison}
 \guideitem{}{Questions and notation}{part-rule}
 \guideitem{}{Earlier results and comparison}{part-lit}
 \noalign{\vspace{9pt}}
 \guidegroup{A common remainder}
 \guideitem{A}{A finite test for sign attainment}{part-A}
 \guideitem{}{Theorem 1. The margin and the count}{thm-1}
 \guideitem{}{Choosing the list}{part-A-s3}
 \guideitem{B}{Deleting a mixed order}{part-B}
 \guideitem{}{Theorem 2. Two classes at the same length}{thm-2}
 \guideitem{}{The incompatible value}{part-B-s6}
 \noalign{\vspace{9pt}}
 \guidegroup{Construction}
 \guideitem{C}{A fixed set of correcting signs}{part-C}
 \guideitem{}{Theorem 3. Correcting a rounded vertex}{thm-3}
 \guideitem{D}{Extending the data and rounding by blocks}{part-D}
 \guideitem{}{Theorem 4. Local queries and discrepancy}{thm-4}
 \guideitem{}{Relation to the inner test}{part-D-s5}
 \guideitem{E}{Computing a sign at a specified length}{part-E}
 \guideitem{}{Theorem 5. The two length costs}{thm-5}
 \noalign{\vspace{9pt}}
 \guideitem{}{Checks, questions and references}{part-end}
\end{tabular*}}
\par\bigskip
\noindent\headword{Reading the proofs.} For the sign count see
\hyperref[part-A-s2]{A~\S{}2}. For the arithmetic obstruction
use \hyperref[part-B-s3]{B~\S{}3} and \hyperref[part-B-s6]{B~\S{}6}.
The constructions need the arithmetic estimates but are independent
of the Fourier probability argument.
\par\medskip
\noindent For individual queries start at \hyperref[thm-5]{Theorem~5}.
The two extensions in its proof use
\hyperref[part-D-s2]{D~\S{}2} and \hyperref[thm-4]{Theorem~4}.
The cost of fetching the original real prefixes is charged in
Theorem~4. Part E supplies its own prefixes.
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
    t = re.sub(r"\bPart ([A-E])\b(?: §(\d+)| \((\d+[a-z]?)\))?",link,t)
    return t.replace("§§",r"\S\S{}").replace("§",r"\S{}")


def inline(par):
    # Process links and TeX before interpreting Markdown emphasis.
    pat = r"(\[[^\]]+\]\(https?://[^)]+\)|\$[^$\n]+\$|\x60[^\x60]+\x60)"
    seq = []
    for i, t in enumerate(re.split(pat, par)):
        if not i%2:
            seq.append(prose(t))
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
    assert 'OpenAI Codex' in credit and date in credit and 'Littlewood polynomials XII' in credit and 'Version 1' in credit and 'v1.11.0' in credit
    doc = [PREAMBLE.replace("@TITLE@", title).replace("@TITLEBLOCK@", title.replace(" to individual",r"\\[1pt]to individual"))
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
                if letter == 'E':
                    doc.append(r'\par\endgroup')
                t = line[3:]
                letter = t[5] if t.startswith('Part ') else 'end'
                seen.append(letter)
                head = t.replace('Part ', '').replace('. ',' / ',1)
                doc.append(r'\major{'+head+'}{'+t+r'}\label{part-'+letter+'}')
            elif line.startswith('### '):
                if line == "### 1. Questions and notation":
                    doc.append(INDEX)
                if (line in ("### References and attribution", "### 2. Earlier results and comparison")
                    or (letter, line[4:6]) in {("A", "3."), ("A", "5."), ("B", "4."), ("D", "5.")}):
                    doc.append(r'\clearpage')
                if line == "### 2. Earlier results and comparison":
                    doc.append(r'\phantomsection\label{part-lit}')
                if letter == "E" and line.startswith("### 4. "):
                    doc.append(r'\begingroup\linespread{.977}\selectfont\setlength{\parskip}{.7pt}')
                    doc.append(r'\setlength{\abovedisplayskip}{5pt}\setlength{\belowdisplayskip}{5pt}')
                section = re.match(r"### (\d+)\.",line)
                doc.append(r'\minor{'+inline(line[4:])+'}')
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
                doc.append(r'\begin{center}\small\begin{tabular}{@{}llll@{}}\hline')
                table = True
            if line.startswith('|---'):
                doc.append(r'\hline')
                continue
            cells = [inline(x.strip()) for x in line[1:-1].split('|')]
            assert len(cells)==4
            doc.append(' & '.join(cells) + r'\\')
            continue
        if line.startswith('**Abstract.'):
            doc.append(r'\noindent\begin{minipage}{\linewidth}\small '+inline(line)+r'\end{minipage}\par\vspace{4pt}')
            continue
        theorem = re.match(r'\*\*Theorem ([1-5])\.\*\*', line)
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
        doc.append(prefix+inline(line))
        new, after = False, False
    assert not table and not ins and seen == list('ABCDE')+['end']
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
    source = Path(__file__).resolve().with_name("remainder-rounding.md")
    target = source.with_suffix(".tex")
    tex = render(source, "Prescribed remainders", "26 December 2026")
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
