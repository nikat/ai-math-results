"""Build a print companion to the 20 source notes with Pandoc 3 and pdfLaTeX.

Run python3 typeset_appendices.py SOURCE_DIRECTORY OUTPUT_DIRECTORY.
The source Markdown is authoritative. The typeset copy consolidates draft
bylines and status notices on the opening page, resolves inter-note links,
and displays other local links as references to the accompanying files.
"""
import re
import subprocess
from pathlib import Path
import sys

# The order and letters follow the proof guide in the article.
chapters = [
    ("00", "Complete", "Decision theorem and proof map"),
    ("A1", "Recognition", "Pruning and initial tests"),
    ("A2", "Eraser", "Tables with an erasing production"),
    ("A3", "Triangular", "Triangular critical tables"),
    ("B", "sink_closed", "Closed critical components"),
    ("C1", "Singleton", "Nonclosed critical singletons"),
    ("C2", "sink_odd", "Odd-determinant subsystems"),
    ("C3", "sink_radix", "The interleaved digit case"),
    ("C4", "Periodic", "Periodic displacements"),
    ("D1", "TraceOdd", "Mixed critical pairs and parity of identity lengths"),
    ("D2", "sink_four", "One copy and four copies"),
    ("D3", "ps_double", "Two copies of the opposite letter"),
    ("D4", "ps_equal", "One copy of each productive letter"),
    ("D5", "Split", "The alternating Gray-code obstruction"),
    ("D6", "sink_inverse", "Positive identities in the inverse case"),
    ("D7", "KModule", "The full module argument"),
    ("E", "irr_proof", "Irreducible triples and the positive identity"),
    ("F", "Costs", "Sharp bounds for program length"),
    ("S1", "ClockSpectra", "Seven spaces, primitive law and prescribed periods"),
    ("S2", "KSupport", "An alternative finite bound"),
]
targets = {name + ".md": tag for tag, name, _ in chapters}
title = "ClockSpectra-Appendices"
preamble = r"""
\documentclass[11pt,a4paper]{article}
\usepackage[margin=25mm,top=25mm,bottom=25mm,headheight=14pt]{geometry}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb,booktabs,microtype,xcolor,fancyhdr,graphicx,array,fancyvrb}
\definecolor{ink}{HTML}{16394C}
\definecolor{accent}{HTML}{087264}
\definecolor{muted}{HTML}{476275}
\usepackage[colorlinks=true,allcolors=accent,bookmarksnumbered=false,bookmarksopen=false]{hyperref}
\hypersetup{pdftitle={Bounded XOR clocks in 2-tag systems — Proof appendices},pdfauthor={Nikita Miropolskiy}}
\pagestyle{fancy}\fancyhf{}
\newcommand\hereid{}\newcommand\herefile{}
\fancyhead[L]{\sffamily\small\textcolor{muted}{Bounded XOR clocks in 2-tag systems}}
\fancyhead[R]{\sffamily\small\textcolor{ink}{\bfseries\hereid}\quad\herefile}
\fancyfoot[L]{\sffamily\small\hyperlink{contents}{Contents}}
\fancyfoot[C]{\sffamily\thepage}
\fancyfoot[R]{\sffamily\small\textcolor{muted}{Proof appendices\enspace/\enspace v3}}
\renewcommand{\headrulewidth}{.25pt}
\renewcommand{\arraystretch}{1.12}
\setlength{\tabcolsep}{5pt}
\setlength{\parindent}{1.25em}
\setlength{\parskip}{2pt}
\setlength{\emergencystretch}{4em}
\setcounter{secnumdepth}{-1}
\makeatletter
\renewcommand\section{\@startsection{section}{1}{\z@}{-4pt}{10pt}{\normalfont\color{ink}\LARGE\bfseries}}
\renewcommand\subsection{\@startsection{subsection}{2}{\z@}{-12pt plus -2pt minus -1pt}{5pt}{\normalfont\color{ink}\large\bfseries}}
\renewcommand\subsubsection{\@startsection{subsubsection}{3}{\z@}{-9pt plus -2pt minus -1pt}{4pt}{\normalfont\color{accent}\normalsize\bfseries}}
\makeatother
\newsavebox{\ProofTable}
\newenvironment{fittable}{\begin{lrbox}{\ProofTable}}{%
  \end{lrbox}\ifdim\wd\ProofTable>\linewidth
    \resizebox{\linewidth}{!}{\usebox{\ProofTable}}%
  \else\usebox{\ProofTable}\fi}
\newcommand{\tightlist}{\setlength{\itemsep}{1pt}\setlength{\parskip}{1pt}}
\newcommand{\entry}[3]{\hyperlink{note#1}{\bfseries #1}&\hyperlink{note#1}{\textcolor{ink}{#2}}&\hyperlink{note#1}{\small\texttt{#3}}&\hyperlink{note#1}{\pageref*{note#1}}\\}
\newcommand{\note}[2]{\clearpage\renewcommand\hereid{#1}\renewcommand\herefile{#2}\hypertarget{note#1}{}\label{note#1}%
\noindent{\small\sffamily\color{accent}\bfseries PROOF NOTES\enspace/\enspace #1}\par\nopagebreak}
\clubpenalty=6000\widowpenalty=6000\displaywidowpenalty=6000
\raggedbottom
\begin{document}
\thispagestyle{empty}\hypertarget{contents}{}\pdfbookmark[1]{Contents}{Index}
\noindent{\sffamily\small\color{accent}\bfseries BOUNDED XOR CLOCKS\quad /\quad THIRD EDITION\hfill 31 DECEMBER 2026}
\par\vspace{10pt}
\noindent{\color{ink}\LARGE\bfseries The four-symbol threshold for bounded\\[3pt] XOR clocks in 2-tag systems\par}
\vspace{6pt}
\noindent Nikita Miropolskiy
\par\vspace{12pt}
\noindent{\color{accent}\sffamily\bfseries PROOF APPENDICES}
\par\smallskip
\noindent Start with the decision theorem. Groups A--F follow the article's proof guide. The final two notes give the structural proof, including the equality cases and their finite test, and an auxiliary bound. Section numbers restart in each note.
\par\vspace{5pt}
{\renewcommand{\arraystretch}{1.15}
\noindent\begin{tabular*}{\linewidth}{@{}l@{\extracolsep{\fill}}llr@{}}
\toprule
\textbf{ID}&\textbf{Topic}&\textbf{Source}&\textbf{Page} \\
\midrule
"""
after_contents = r"""
\bottomrule
\end{tabular*}}
\vfill
{\small\noindent Select any entry to open its proof. The Contents link at the foot of each page returns here. File references point to the v3 source bundle, which includes the programs and their recorded output. The Markdown notes are authoritative.\par
\smallskip\noindent ChatGPT and Codex did most of the research work. The proofs combine mathematical arguments and finite calculations. Lean verifies the main results independently of these programs.\par}
"""

def esc(s):
    return s.replace('_',r'\_')

def local(m):
    address=m.group(1).replace(r'\#','#')
    if address.startswith('https:'):
        return m.group(0)
    label=m.group(2) or r'\texttt{'+esc(address)+'}'
    if address=='Complete.md#5-reproduction-and-scope-of-the-checks':
        return r'\hyperlink{replay}{'+label+'}'
    if address in targets:
        return r'\hyperlink{note'+targets[address]+'}{'+label+'}'
    if not (src/address.split('#')[0]).exists():
        raise ValueError("Missing file "+address)
    return label

def table(m):
    spec, header, body=m.groups()
    if header.startswith('Command & Calculation'):
        spec=r'l>{\raggedright\arraybackslash}p{.60\linewidth}'
    if header.startswith('Rows after counting'):
        spec='p{.24\\linewidth}p{.45\\linewidth}l'
        header=header.replace('Rows after counting only','Counts of')
    if header.startswith('Class & Full masks'):
        spec='llp{.35\\linewidth}>{\\raggedleft\\arraybackslash}p{.28\\linewidth}'
    return (r'\begin{center}\small\begin{fittable}\begin{tabular}{@{}'+spec+r'@{}}\toprule'+
            '\n'+header+r'\midrule'+'\n'+body+r'\bottomrule\end{tabular}\end{fittable}\end{center}')

def convert(name):
    md=(src/(name+'.md')).read_text(encoding='utf-8')
    md=re.sub(r'(?im)^(?:2[89]|3[01]) December 2026(?: · Second edition)?\.? *|^Working notes, 28 December 2026\. *','',md)
    md=re.sub(r' *ChatGPT and Codex did most of the research work(?: on this work)?\.', '', md)
    md=re.sub(r' *This draft (?:is not independently refereed or formally verified|has not been independently refereed or formally verified)\.', '', md)
    md=md.replace('−4','$-4$')
    t = subprocess.run(['pandoc','-f','markdown-auto_identifiers-smart','-t','latex','--no-highlight','--columns=500','--wrap=none'],input=md,capture_output=True,text=True,check=True).stdout
    # Fail if a delimiter is lost in conversion, including in headings and tables.
    nin=t.count(r'\(')
    nd=t.count(r'\[')
    if (md.count('$$')!=2*nd or md.count('$')!=2*nin+4*nd):
        raise ValueError('Math conversion mismatch in '+name+f' with {nin} inline and {nd} display equations')
    print(name,nin,nd)
    t=re.sub(r'\\(?:url|href)\{([^}]+)\}(?:\{([^{}]*)\})?',local,t)
    if re.search(r'\\(?:url|href)\{(?!https:)',t):
        raise ValueError('Unresolved link in '+name)
    t=re.sub(r'\\begin\{longtable\}\[\]\{@\{\}([rlc]+)@\{\}\}\s*\\toprule\\noalign\{\}\s*(.*?)\\midrule\\noalign\{\}\s*\\endhead\s*\\bottomrule\\noalign\{\}\s*\\endlastfoot\s*(.*?)\\end\{longtable\}',table,t,flags=re.S)
    if 'longtable' in t:
        raise ValueError('Unexpected table format in '+name)
    t=t.replace(r'\begin{verbatim}',r'\begin{Verbatim}[fontsize=\small]').replace(r'\end{verbatim}',r'\end{Verbatim}')
    t=t.replace(r'\textbackslash to ', ' to ').replace(r'\textbackslash{} ', ' ').replace(r'\textbackslash ne', ' unequal to ').replace(r'\textbackslash mid ', ' divides ')
    t=t.replace(r'\texttt{',r'{\small\ttfamily ')
    t=t.replace(r'singleton\_source.py',r'singleton\_\allowbreak source.py')
    t=t.replace(r'\{\varepsilon,A,B,BAB,AA\}',r'\{\varepsilon,A,B,\allowbreak BAB,AA\}')
    if name=='Complete':
        t=t.replace(r'\subsection{5. Reproduction and scope of the checks}',r'\subsection{5. Reproduction and scope of the checks}\hypertarget{replay}{}')
    if name in ['sink_closed','sink_four','sink_inverse','Costs']:
        t = r'\setlength{\parskip}{0pt}\setlength{\abovedisplayskip}{6pt}\setlength{\belowdisplayskip}{6pt}\setlength{\belowdisplayshortskip}{4pt}\linespread{.985}\selectfont'+'\n'+t
    else:
        t = r'\linespread{1}\selectfont\normalsize\setlength{\parskip}{2pt}'+'\n'+t
    if name=='sink_four':
        t=t.replace(r'\linespread{.985}',r'\linespread{.955}')
    if name=='irr_proof':
        t=t.replace(r'{\small\ttfamily ClockSpectra.md}',r'{\small\ttfamily Clock\allowbreak Spectra.md}')
        t=t.replace(r'D=BA,\qquad K=D^2,\qquad R=[B,K],\qquad J=',r'D=BA,\quad K=D^2,\quad R=[B,K],\quad J=')
    return t

def manuscript():
    s = [preamble]
    prev=''
    for tag,name,caption in chapters:
        if prev and prev!=tag[0]:
            s.append(r'\addlinespace[3pt]')
        prev=tag[0]
        s.append(r'\entry{'+tag+'}{'+caption+'}{'+esc(name)+'.md}')
    s.append(after_contents)
    for tag,name,caption in chapters:
        s.extend([r'\note{'+tag+'}{'+esc(name)+'.md}',convert(name)])
    return '\n'.join(s+[r'\end{document}'])

if __name__=='__main__':
    src=Path(sys.argv[1]).resolve()
    out=Path(sys.argv[2]).resolve()
    out.mkdir(exist_ok=True,parents=True)
    (out/(title+'.tex')).write_text(manuscript(),encoding='utf-8')
    for run in range(2):
        cmd=['pdflatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error','-jobname='+title,
             title+'.tex']
        job=subprocess.run(cmd,cwd=out,capture_output=True,text=True,errors='replace')
        if job.returncode:
            print(job.stdout[-1200:])
            raise SystemExit(1)
    for line in job.stdout.splitlines():
        if re.search('Warning|full|character|written on',line):
            print(line)
