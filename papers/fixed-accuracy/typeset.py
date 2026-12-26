"""Markdown to TeX and optional offline PDF for Littlewood polynomials XVII.
Adapted from the Littlewood papers' CC0 Markdown and TeX typesetter.
With no flags compare the generated TeX. Use --write to regenerate it.
To typeset the PDF use --pdf with Tectonic and cached TeX files.
"""
from pathlib import Path
import argparse, os, re, subprocess
from tempfile import TemporaryDirectory
from hashlib import sha256

PREAMBLE = r"""% Generated from Markdown. Littlewood polynomials XVII, Version 1, v1.16.0.
\documentclass[11pt,a4paper]{article}
\usepackage[inner=26mm,outer=26mm,top=27mm,bottom=28mm,headheight=15pt,headsep=13pt]{geometry}
\usepackage{amsmath,amssymb,graphicx,xcolor}
% The hat accents only R. Use the single-letter glyph for Unicode extraction.
\renewcommand{\widehat}{\hat}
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
 pdfsubject={Littlewood polynomials XVII, Combinatorial Number Theory, Version 1, v1.16.0},pdfdisplaydoctitle=true}
\newcommand{\runningtitle}{@SHORT@}
\makeatletter
\def\@oddhead{\vbox{\hbox to\textwidth{\footnotesize\sffamily\color{soft}%
  \textbf{Alext512's Research Lab}\enspace\textbar\enspace Littlewood polynomials XVII\hfil \runningtitle}%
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
\noindent{\small\sffamily\bfseries\color{pine}LITTLEWOOD POLYNOMIALS\quad XVII\hfill COMBINATORIAL NUMBER THEORY}
\par\vspace{7pt}
\noindent\begin{minipage}{\textwidth}\raggedright
  {\fontsize{21}{24}\selectfont\bfseries\color{ink}@TITLEBLOCK@\par}
\end{minipage}
\par\vspace{7pt}
\noindent{\sffamily\color{soft}\textbf{OpenAI Codex}\enspace\textbar\enspace Alext512's Research Lab\hfill Version 1\enspace\textbar\enspace v1.16.0\enspace\textbar\enspace @DATE@}\par
\vspace{5pt}{\color{pine}\hrule height .8pt}\vspace{10pt}
"""

INDEX = r"""\major{Contents}{Contents and reading guide}\label{part-map}
\par\medskip
\noindent For the two sign implications read Parts A--C. For the cost of deciding
at relative accuracy, use the test in Part A and the lists and algorithm
in Parts D--F. Only the improvement in Part E \S{}4 uses mixed integer programming.
\par\bigskip
{\sffamily\small\setlength{\tabcolsep}{6pt}\renewcommand{\arraystretch}{1.35}
\noindent\begin{tabular*}{\linewidth}{@{}l@{\hspace{1em}}l@{\extracolsep{\fill}}r@{}}
 \guidegroup{The two results}
 \guideitem{}{Sign implications and cost}{part-rule}
 \guideitem{}{Earlier results and the proof}{part-comparison}
 \noalign{\vspace{8pt}}
 \guidegroup{Comparison and exact-order existence}
 \guideitem{A}{The joint comparison}{part-A}
 \guideitem{}{What the comparison can lose}{part-A-s3}
 \guideitem{B}{Necessary data and the change of scale}{part-B}
 \guideitem{}{Normalizing the binary readings}{part-B-s3}
 \guideitem{}{One time change for all primes}{part-B-s5}
 \guideitem{C}{From the comparison to signs}{part-C}
 \guideitem{}{Odd rows and a size bound}{part-C-s2}
 \guideitem{}{A single integral lift}{part-C-s5}
 \guideitem{}{Summing the costs}{part-C-s7}
 \noalign{\vspace{8pt}}
 \guidegroup{Deterministic computation}
 \guideitem{D}{Polynomial lists for bounded primes}{part-D}
 \guideitem{}{Localizing the units}{part-D-s4}
 \guideitem{}{Joining the blocks with signed exponents}{part-D-s5}
 \guideitem{E}{Larger primes in one real test}{part-E}
 \guideitem{}{Computing the histograms}{part-E-s3}
 \guideitem{}{Optional improvement at exponent one}{part-E-s4}
 \guideitem{F}{The algorithm and its cost}{part-F}
 \guideitem{}{Two calls and the initial tests}{part-F-s2}
 \guideitem{}{Counting bases and operations}{part-F-s3}
 \noalign{\vspace{8pt}}
 \guideitem{}{Checks, questions and references}{part-end}
\end{tabular*}}
\par\bigskip
\noindent\headword{Notation.} Section and equation numbers restart
in each part. Roman numerals refer to earlier papers in this series.
Links in the references give the editions used.
\clearpage\renewcommand{\runningtitle}{Results and earlier work}
\phantomsection\label{part-rule}\addcontentsline{toc}{section}{Results and earlier work}
"""


def prose(t):
    t = t.replace('_',r'\_').replace('&',r'\&').replace('%',r'\%')
    def link(m):
        idx = 'part-'+m[1]
        desc = 'Part~'+m[1]
        if m[2]:
            idx += '-s'+m[2]
            desc += r', \S{}'+m[2]
        if m[3]:
            idx += '-e'+m[3]
            desc += '~('+m[3]+')'
        return r"\hyperref["+idx+"]{"+desc+"}"
    t = re.sub(r"(?<!XIV, )\bPart ([A-F])\b(?:, §(\d+)| \((\d+[a-z]?)\))?",link,t)
    return t.replace("§§",r"\S\S{}").replace("§",r"\S{}")


def inline(par):
    # Process links and TeX before interpreting Markdown emphasis.
    pat = r"(\[[^\]]+\]\(https?://[^)]+\)|\$[^$\n]+\$|\x60[^\x60]+\x60)"
    seq = []
    for i, t in enumerate(re.split(pat, par)):
        if not i%2:
            desc = prose(t)
            desc = re.sub(r'(?<!Part B, )(?<!Introduction, )(?<!5, )\b(Theorem|Lemma) ([1-5])\b(?!\.\*\*|\.\d)', r'\\hyperref[thm-\2]{\1~\2}', desc)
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
    assert 'OpenAI Codex' in credit and date in credit and 'Littlewood polynomials XVII' in credit and 'Version 1' in credit and 'v1.16.0' in credit
    doc = [PREAMBLE.replace("@TITLE@", title).replace("@TITLEBLOCK@", title.replace(" at fixed",r"\\[1pt]at fixed"))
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
                # Use single-glyph delimiters for reliable PDF text extraction.
                body = body.replace(r'\left|',r'\tallbar ').replace(r'\right|',r'\tallbar ')
                body = re.sub(r'[ \t]+$', '', body, flags=re.MULTILINE)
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
                if line == "### Results":
                    doc.append(INDEX)
                    letter = 'intro'
                if line == "### Earlier results and the proof":
                    doc.append(r'\phantomsection\label{part-comparison}')
                section = re.match(r"### (\d+)\.",line)
                if (line == "### References and attribution" or
                    (section and (letter, section[1]) in {("B", "4"), ("C", "3"), ("E", "4")})):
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
        theorem = re.match(r'\*\*(?:Theorem|Lemma) ([1-5])\.\*\*', line)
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
        doc.append(prefix+inline(line))
        new, after = False, False
    assert not ins and seen == list('ABCDEF')+['end']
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
    source = Path(__file__).resolve().with_name("fixed-accuracy.md")
    target = source.with_suffix(".tex")
    tex = render(source, "Fixed relative accuracy", "26 December 2026")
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
