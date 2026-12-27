# Reproducing the draft · 复核工作稿

Run commands from the project root. For the ZIP, verify the untouched extraction before installing dependencies or running builds. Use a separate working copy for regeneration. The PDF and image generators replace their own outputs.

在项目根目录执行命令。请先校验刚解压的文件，再安装依赖或进行构建。建议在副本中重新生成论文和图表，生成器会覆盖相应的输出文件。

## Archive · 文件包

Check the external checksum beside the ZIP with `shasum -a 256 -c DeepSleep-working-draft.zip.sha256` or `sha256sum -c DeepSleep-working-draft.zip.sha256`. Extract into an empty folder and enter the extracted `DeepSleep` directory.

在 ZIP 所在目录核对外部校验和。解压到空目录，进入解压得到的 `DeepSleep` 文件夹。

```sh
python3 verification/package.py verify
```

The check requires the exact list of regular files plus `SHA256SUMS`, compares every digest and checks local document links. Build a new archive from the enumerated files with `python3 verification/package.py build`. It writes the ZIP and its checksum under `dist/`. The manifest belongs to the ZIP. The repository itself can contain development files.

校验程序核对文件清单、每个文件的摘要以及文档内的相对链接。构建命令按固定清单打包，在 `dist/` 中生成 ZIP 和外部校验和。压缩包内含清单，源代码工作区可以另含开发文件。

The build also writes `DeepSleep-social.zip` and its own external checksum. This smaller ZIP contains the four [social posters](../posters/README.md) and two captions. The builder checks each member against the full draft. The `verify` command applies to the full draft extraction only.

构建命令还生成 `DeepSleep-social.zip` 和对应的外部校验和。这个小包只含四张社交平台海报和两份文案，构建时逐一与完整工作稿核对。`verify` 命令仅用于解压后的完整工作稿。

## Numerical checks · 数值复核

Use a Python 3.13 environment outside the clean extraction. Tests used Python 3.13.3 and the versions in [requirements.txt](../requirements.txt).

请在解压目录之外准备 Python 环境。测试版本为 Python 3.13.3，依赖版本见上方文件。

```sh
python3 -m pip install -r requirements.txt
python3 verification/check.py
```

The checks compare all 42 displayed equations, 37 notation rows, the main values in Tables 1–3 and 17 ordered reference links. They test the rolling condition on uneven and stepwise growth, the 32.27% counterexample and four skill curves. For 32 sets of parameters, quadrature checks the gain identity and the optimum against 729 piecewise allocations and one continuous ramp each. Bisection checks the static-work optimizer at 108,800 points of Figure 3c. These finite tests supplement the proofs.

程序核对中英文版全部 42 个独立公式、37 行符号表、表 1 至表 3 的主要数值和 17 条文献链接。检验范围包括不均匀与阶梯式增长、32.27% 的反例及四种学习曲线。对每组参数，数值积分检验收益恒等式，并将最优策略与 729 种分段分配及一种连续变化的分配比较，共 32 组。另用二分法独立核验图 3c 的 108,800 个网格点。有限算例用于补充论文证明。

## Figures and papers · 插图与论文

```sh
python3 paper/plot_phd_deep_sleep_law.py
python3 web/horizon.py
(cd paper && tectonic phd_deep_sleep_law.tex)
python3 paper/build_chinese.py
```

The plots use vector PDF and 600 dpi PNG. The animation uses Pillow and Matplotlib's DejaVu and Computer Modern fonts. The English paper builds from TeX. The Chinese generator converts Markdown with Pandoc and uses xeCJK with Fandol fonts. Both PDFs embed the vector figures. Tested with Tectonic 0.17.0 and Pandoc 3.9. Tectonic may fetch TeX packages on the first run. Rendered content is the comparison target across environments. PDF metadata, fonts and library versions can change file hashes.

插图输出为矢量 PDF 和 600 dpi PNG。动画使用 Pillow 和 Matplotlib 自带的 DejaVu 与 Computer Modern 字体。英文版由 TeX 编译，中文版通过 Pandoc 转换 Markdown 后使用 xeCJK 与 Fandol 字体排版，两版均嵌入矢量图。首次编译可能需要下载宏包。不同环境下的 PDF 元数据、字体和软件版本可能影响文件摘要，重新编译时请比较排版和内容。

## Lean 4 · 形式化证明

From the project root, use Elan and Python 3.10 or later. The first run needs network access for the pinned dependencies.

在项目根目录使用 Elan 与 Python 3.10 或更高版本执行下列命令。首次运行需要联网获取固定版本的依赖。

```sh
python3 verification/lean.py --cache --fresh
```

[The proof guide](../lean/README.md) links each claim to its source. The [driver](lean.py) checks the public theorem inventory against [Audit.lean](../lean/Audit.lean), rejects any unlisted axiom dependency and runs both kernel replays with one worker. Omit `--cache` when dependencies are ready. For a shorter run, omit `--fresh` to replay only the project modules against their imports.

[证明指南](../lean/README.md)列出命题与源码的对应关系。[检查程序](lean.py)核对公开定理清单，检查公理依赖，并以单线程执行两次内核重放。已有依赖时可以省略 `--cache`。若省略 `--fresh`，则在已导入依赖的环境中逐个重放项目模块。

## Offline guide · 离线演示

The guides need only a browser. For automated checks, use Node.js with the Playwright package and its Chromium browser installed. Tests used Node 26.0.0 and Playwright 1.62.1. To use a locally installed Chromium-compatible browser, set `CHROME_BIN` to its executable path.

普通阅读只需浏览器。自动测试使用 Node.js、Playwright 和 Chromium。若使用本机已有的兼容浏览器，可用环境变量 `CHROME_BIN` 指定可执行文件路径。

```sh
node verification/guide.cjs
```

The theme checks cover light and dark system changes, saved choices, the language switch, reset and animation playback. Both chart palettes come from the same generator.

主题测试涵盖系统明暗变化、记住用户选择、切换语言、重置参数和动画播放。两套配色由同一个绘图程序生成。

The test opens both language editions from disk with networking disabled at widths of 375 and 1280 pixels. It checks playback, layout, language changes, the controls for upgrades, skill and mixed schedules, and numerical boundary cases. Independent calculations cover 276 upgrade scenarios, 16 skill scenarios and 10,206 four-block schedules.

测试在断网状态下从本地打开两个语言版本，分别检查 375 和 1280 像素宽度下的动画、排版、语言切换、升级、学习和混合策略控件及边界情形。独立数值对照涵盖 276 种升级情形、16 种学习情形及 10,206 种四段式训练安排。
