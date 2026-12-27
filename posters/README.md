# Theorem 1.1 · 大睡觉定理

The posters highlight **at least 63.21%**. Under equal fixed skill and shared productivity $e^t$, a student working only in the final year matches that year's output of a peer working from day one. The DeepSleep function $\mathcal{S}(x)$ measures the share of the peer's total. The story format shows the split for four years.

海报突出定理 1.1 的结论。两人能力相同且不变，生产率均按 $e^t$ 增长。即使只做最后一年，也能完成全程投入者**至少 63.21%** 的工作。大睡觉函数 $\mathcal{S}(x)$ 给出这一比例。竖版另附四年制示例。

| Format · 规格 | English | 简体中文 |
|---|---|---|
| Feed · 朋友圈及 Instagram 帖子 · 1080 × 1350 | [PNG](DeepSleep-EN-feed.png) | [PNG](DeepSleep-ZH-feed.png) |
| Story · 全屏竖版 · 1080 × 1920 | [PNG](DeepSleep-EN-story.png) | [PNG](DeepSleep-ZH-story.png) |
| Caption · 社交平台文案 | [Text](caption-EN.txt) | [文字](caption-ZH.txt) |
| Print · 打印版 | [PDF](print/DeepSleep-EN.pdf) | [PDF](print/DeepSleep-ZH.pdf) |
| 600 dpi · 3240 × 4050 | [PNG](print/DeepSleep-EN-600dpi.png) | [PNG](print/DeepSleep-ZH-600dpi.png) |
| Assumptions and proof · 假设与证明 | [Paper](../paper/phd_deep_sleep_law.pdf) | [论文](../paper/DeepSleep_CN.pdf) |

The date under the author's name in the papers records completion of the Lean proof. The 600 dpi PNG export prints at 5.4 × 6.75 inches. Its typography is rendered at the export resolution. The underlying [illustration and prompt](source/illustration.md) document the original 1774 × 887 raster artwork. The PDF retains scalable type and a vector capital 𝒮.

日期指 Lean 形式化证明的完成日期。600 dpi PNG 的打印尺寸为 5.4 × 6.75 英寸。文字按导出分辨率排版，插画原图为 1774 × 887 像素。PDF 保留可缩放文字和矢量花体大写字母 𝒮。

## Regeneration · 重新生成

Open the [template](source/poster.html) locally. Append `#en-feed`, `#en-story`, `#zh-feed` or `#zh-story` to the file URL. To regenerate the eight image and PDF outputs, run the [renderer](source/render.cjs) from the project root with Node.js 22.2 or newer, Playwright and Chromium installed. Set `CHROME_BIN` to select an existing Chromium-compatible browser. The original layout uses the macOS fonts Avenir Next, Baskerville, PingFang SC, Songti SC and Times New Roman. Font substitutions can change line breaks.

本地打开排版模板，在文件地址末尾加上相应的语言和版式标记。安装 Node.js、Playwright 和 Chromium 后，在项目根目录运行以下命令，可重新生成两种语言共八份图片和 PDF。字体替换可能改变断行。

```sh
node posters/source/render.cjs
```
