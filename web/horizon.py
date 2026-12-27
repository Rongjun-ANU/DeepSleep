"""Render the poster and GIF with Matplotlib's Computer Modern and DejaVu fonts."""

from functools import lru_cache
from importlib.util import find_spec
from math import expm1
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont


WIDTH, HEIGHT = 960, 540
SCALE = 2
LIMIT = -expm1(-1)
FONTS = Path(find_spec("matplotlib").origin).parent / "mpl-data/fonts/ttf"


def fraction(years):
    return LIMIT / -expm1(-years)


def position(year):
    return 108 + (year - 2) * 79


def ordinate(share):
    return 405 - (share - 0.6) * 1810


@lru_cache(None)
def font(name, size):
    return ImageFont.truetype(str(FONTS / f"{name}.ttf"), size * SCALE)


def frame(year, dark=False):
    if dark:
        PAPER, INK, GREEN, RED = "#101f31", "#edf2f6", "#6addcb", "#ff9879"
        rule, grid, guide, past, future = "#40586d", "#30465b", "#56847f", "#305960", "#273e53"
    else:
        PAPER, INK, GREEN, RED = "#f8f7f2", "#142e32", "#00685e", "#bd452b"
        rule, grid, guide, past, future = "#b8c9c4", "#ccd9d5", "#a9c8c0", "#b6d4cd", "#e2e6e2"
    image = Image.new("RGB", (WIDTH * SCALE, HEIGHT * SCALE), PAPER)
    draw = ImageDraw.Draw(image)

    def label(x, y, text, color=INK, face="DejaVuSans", size=30, anchor="mm"):
        draw.text((x * SCALE, y * SCALE), text, fill=color,
                  anchor=anchor, font=font(face, size))

    def line(points, color, width):
        draw.line([(x * SCALE, y * SCALE) for x, y in points],
                  fill=color, width=width * SCALE, joint="curve")

    def dot(x, y, radius, color):
        draw.ellipse(((x - radius) * SCALE, (y - radius) * SCALE,
                      (x + radius) * SCALE, (y + radius) * SCALE), fill=color)

    # Computer Modern Symbols maps the calligraphic 𝒮 to the ASCII S slot.
    label(36, 69, "S", GREEN, "cmsy10", 41, "ls")
    label(64, 69, f"({year}) ≈ {fraction(year):.4%}", GREEN, "DejaVuSans-Bold", 38, "ls")
    label(924, 55, f"1 − e⁻¹ ≈ {LIMIT:.4%}", RED, "DejaVuSans", 36, "rm")
    line([(36, 92), (924, 92)], rule, 2)

    for percentage in (60, 65, 70, 75):
        y = ordinate(percentage / 100)
        label(90, y, f"{percentage}%", anchor="rm")
        line([(108, y), (904, y)], grid, 2)
    for x in range(108, 904, 26):
        line([(x, ordinate(LIMIT)), (min(x + 16, 904), ordinate(LIMIT))], RED, 4)

    # The continuous extension connects the integer program lengths.
    curve = [(position(i / 40), ordinate(fraction(i / 40))) for i in range(80, 481)]
    line(curve, guide, 4)
    line(curve[:(year - 2) * 40 + 1], GREEN, 6)
    for t in range(2, year + 1):
        dot(position(t), ordinate(fraction(t)), 6, GREEN)
    cursor_x, cursor_y = position(year), ordinate(fraction(year))
    line([(cursor_x, cursor_y), (cursor_x, 429)], GREEN, 3)
    dot(cursor_x, cursor_y, 16, PAPER)
    dot(cursor_x, cursor_y, 12, GREEN)
    dot(cursor_x, cursor_y, 4, PAPER)

    # One marker for each admissible integer program length in this animation.
    for t in range(2, 13):
        x = position(t)
        fill = GREEN if t == year else past if t < year else future
        draw.rounded_rectangle(((x - 31) * SCALE, 429 * SCALE,
                                (x + 31) * SCALE, 451 * SCALE), 4 * SCALE, fill)
        label(x, 486, str(t), GREEN if t == year else INK,
              "DejaVuSans-Bold" if t == year else "DejaVuSans", 32)
    label(38, 486, "x", INK, "DejaVuSerif-Italic", 36)
    return image.resize((WIDTH, HEIGHT), Image.Resampling.LANCZOS).quantize(
        colors=128, dither=Image.Dither.NONE)


def render(dark):
    suffix = "-dark" if dark else ""
    frames = [frame(year, dark) for year in range(2, 13)]
    frames[5 - 2].save(Path(__file__).with_name(f"poster{suffix}.png"))
    frames[0].save(
        Path(__file__).with_name(f"horizon{suffix}.gif"),
        save_all=True, append_images=frames[1:], loop=0,
        duration=[1300, 1000, 1700, 1700, 800, 800, 800, 800, 800, 800, 2000],
    )


if __name__ == "__main__":
    render(False)
    render(True)
