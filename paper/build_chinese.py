"""Typeset the Chinese reading edition from DeepSleep_CN.md and the three vector figures.

Run with Python 3.10+, Pandoc 3.9 and Tectonic 0.17. Tectonic's TeX Live
bundle supplies xeCJK and Fandol fonts. The first run may need network access.
"""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PAPER = Path(__file__).resolve().parent
HEADER = r"""
\documentclass[11pt,a4paper]{article}
\usepackage[margin=22mm]{geometry}
\usepackage{amsmath,amssymb,graphicx,booktabs,xcolor,enumitem,titlesec,fancyhdr}
\usepackage{xeCJK}
\setCJKmainfont[BoldFont=FandolSong-Bold.otf,ItalicFont=FandolKai-Regular.otf]{FandolSong-Regular.otf}
\setCJKmonofont{FandolFang-Regular.otf}
\definecolor{ink}{rgb}{0.065,0.17,0.26}
\definecolor{teal}{rgb}{0.00,0.35,0.36}
\usepackage[colorlinks=true,linkcolor=teal,citecolor=teal,urlcolor=teal,
  pdfauthor={Rongjun Huang},pdftitle={大睡觉定理},
  pdfsubject={指数技术进步下的科研产出、人类学习与最优时间分配。简体中文工作稿。}]{hyperref}
\pagestyle{fancy}
\fancyhf{}
\lhead{\small 大睡觉定理}
\rhead{\small\textit{R. Huang}}
\cfoot{\small\thepage}
\setlength{\headheight}{15pt}
\setcounter{secnumdepth}{0}
\setlength{\parindent}{0pt}
\setlength{\parskip}{3pt}
\setlength{\emergencystretch}{1em}
\renewcommand{\arraystretch}{1.18}
\renewcommand{\baselinestretch}{1.12}
\titleformat{\section}{\large\bfseries\color{ink}}{}{0pt}{}[\titlerule]
\titleformat{\subsection}{\normalsize\bfseries\color{ink}}{}{0pt}{}
\titlespacing*{\section}{0pt}{12pt}{5pt}
\titlespacing*{\subsection}{0pt}{7pt}{3pt}
\setlist{topsep=2pt,parsep=0pt,leftmargin=1.8em}
\newcommand{\tightlist}{\setlength\itemsep{2pt}\setlength\parskip{0pt}}
\raggedbottom
\widowpenalty=10000
\clubpenalty=10000
\begin{document}
\setlength{\abovedisplayskip}{6pt}
\setlength{\belowdisplayskip}{6pt}
\setlength{\abovedisplayshortskip}{3pt}
\setlength{\belowdisplayshortskip}{4pt}
\thispagestyle{plain}
"""


def latex(markdown):
    return subprocess.run(
        ["pandoc", "-f", "markdown-implicit_figures", "-t", "latex",
         "--shift-heading-level-by=-1", "--wrap=none"],
        input=markdown, text=True, encoding="utf-8", check=True,
        capture_output=True,
    ).stdout.strip()


def table(match):
    caption, rows = match.groups()
    number = int(re.match(r"\*\*表 (\d+)。", caption)[1])
    columns = {1: "rlrrr", 2: "lrl", 3: "rrr", 4: r"lp{0.675\linewidth}r"}[number]
    notation = number == 4
    lines = [r"\begin{minipage}{\linewidth}\small " + latex(caption),
             r"\par\medskip\centering\setlength{\tabcolsep}{3pt}",
             r"\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}" + columns + r"@{}}\toprule"]
    if notation:
        lines.insert(1, r"\renewcommand{\arraystretch}{1.12}")
    for i, row in enumerate(rows.splitlines()):
        if notation and i in (11, 17, 21, 28):
            lines.append(r"\midrule")
        if i == 1:
            lines.append(r"\midrule")
        else:
            cells = [c.strip() for c in row.strip("|").split("|")]
            lines.append(latex(" QQQ ".join(cells)).replace(" QQQ ", " & ") + r"\\")
    return "\n".join(lines + [r"\bottomrule\end{tabular*}\end{minipage}"])


def figure(match):
    name, caption = match.groups()
    width = {"fig0": "0.81", "fig1": "0.83", "fig2": "1"}[Path(name).stem.split("_")[0]]
    return (r"\begin{minipage}{\linewidth}\centering\includegraphics[width="
            + width + r"\linewidth]{" + name + r".pdf}\par\medskip"
            + r"\raggedright\small " + latex(caption) + r"\end{minipage}")


def source():
    markdown = (PAPER / "DeepSleep_CN.md").read_text(encoding="utf-8")
    title, subtitle, byline, _, body = markdown.split("\n\n", 4)
    author, proof_date = byline.split("<br>\n", 1)
    front = (r"\begin{center}{\LARGE\bfseries\color{ink}" + title.removeprefix("# ")
             + r"}\\[7pt]{\large\color{ink}" + subtitle.strip("*") + r"}\\[8pt]"
             + author + r"\\[4pt]{\small\color{teal}" + proof_date
             + r"\quad$\cdot$\quad 简体中文工作稿}\end{center}")
    body = body.replace("年⁻¹", r"年$^{-1}$")
    body = body.replace("[绘图脚本](plot_phd_deep_sleep_law.py)",
                        r"绘图脚本 \texttt{plot\_phd\_deep\_sleep\_law.py}")
    blocks = []

    def block(render):
        def substitute(match):
            blocks.append(render(match))
            return f"PRINTBLOCK{len(blocks)}\n"
        return substitute

    body = re.sub(r"(\*\*表 \d+。.*)\n\n((?:\|.+\|(?:\n|$))+)", block(table), body)
    body = re.sub(r"!\[.*?\]\((figures/\w+)\.png\)\n\n(\*\*图 \d+。.*)", block(figure), body)
    body = latex(body)
    if len(blocks) != 7 or re.findall(r"\\tag\{(\d+)\}", body) != list(map(str, range(1, 23))):
        raise ValueError("Expected four tables, three figures, and equations 1–22")
    for i, content in enumerate(blocks, 1):
        if body.count(f"PRINTBLOCK{i}") != 1:
            raise ValueError("Unexpected layout of figures and tables")
        body = body.replace(f"PRINTBLOCK{i}", content)
    body = body.replace(r"\begin{quote}", r"\begingroup\small\color{teal}")
    body = body.replace(r"\end{quote}", r"\par\endgroup")
    # Set the mostly Latin bibliography independently of the CJK text.
    body = body.replace(r"\section{参考文献}",
                        r"\section{参考文献}\linespread{1.16}\selectfont")
    body = body.replace(r"\section{符号表}",
                        r"\clearpage\linespread{1.12}\selectfont\section{符号表}")
    for start in (r"\subsection{1.2.", r"\subsection{1.3.", r"\subsection{2.2.",
                  r"\section{3.", r"\section{4.", r"\textbf{两率相等的情形。}", r"\section{5.",
                  r"\textbf{四年制算例。}", r"\emph{证明。} 当 \(\Delta\le0\)",
                  r"\begin{minipage}{\linewidth}\small \textbf{表 3。}",
                  r"\textbf{与植物生长模型的联系。}", r"\section{参考文献}"):
        if body.count(start) != 1:
            raise ValueError(f"Expected a unique page break at {start}")
        body = body.replace(start, r"\clearpage" + "\n" + start)
    for start, end in ((r"\subsection{2.2.", r"\section{3."),
                       (r"\section{4.", r"\textbf{两率相等的情形。}")):
        body = body.replace(start, r"\linespread{1.02}\selectfont" + "\n" + start)
        body = body.replace(end, r"\linespread{1.12}\selectfont" + "\n" + end)
    return HEADER + front + "\n\n" + body + "\n" + r"\end{document}"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "figures").mkdir()
        for pdf in (PAPER / "figures").glob("fig*.pdf"):
            shutil.copyfile(pdf, work / "figures" / pdf.name)
        (work / "DeepSleep_CN.tex").write_text(source(), encoding="utf-8")
        subprocess.run(["tectonic", "DeepSleep_CN.tex"], cwd=work, check=True)
        shutil.copyfile(work / "DeepSleep_CN.pdf", PAPER / "DeepSleep_CN.pdf")

