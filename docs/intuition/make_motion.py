"""Run python make_motion.py with Pillow and NumPy to save motion.gif here.

Counterexample A, gradient covariance. The softmax for the first of two
identical logits is s = 1 / (2 + exp(d1) + exp(d2)). Its weight is s**2.
Dots are Gaussian quantiles on a spiral. Moments use separate quadrature.
"""
from functools import lru_cache
from math import cos, log, pi, sin, sqrt
from pathlib import Path

import numpy as np
from PIL import Image, ImageDraw, ImageFont

WIDTH, HEIGHT, SCALE = 840, 420, 2
NAVY, TEXT, MUTED, GRID = "#0B192B", "#FFF4DB", "#B1C6D9", "#2B435B"
TEAL, GOLD, CORAL = "#49DBCA", "#FFCA62", "#FF856E"


@lru_cache(None)
def font(size, style):
    faces = {"normal": ("segoeui.ttf", "DejaVuSans.ttf"),
             "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
             "mono": ("consola.ttf", "DejaVuSansMono.ttf")}
    for name in faces[style]:
        try:
            return ImageFont.truetype(name, size * SCALE)
        except OSError:
            pass
    return ImageFont.load_default(size=size * SCALE)


def xy(x, y):
    return round(x * SCALE), round(y * SCALE)


def label(x, y, string, size=18, color=TEXT, style="normal", anchor="mm"):
    draw.text(xy(x, y), string, fill=color, font=font(size, style), anchor=anchor)


def line(points, color=GRID, width=1):
    draw.line([xy(x, y) for x, y in points], fill=color, width=round(width * SCALE),
              joint="curve")


def dot(x, y, radius, color):
    draw.ellipse([xy(x - radius, y - radius), xy(x + radius, y + radius)], fill=color)


def box(x1, y1, x2, y2, color, radius=4):
    draw.rounded_rectangle([xy(x1, y1), xy(x2, y2)], radius * SCALE, fill=color)



def weight(x, y, beta):
    factor = 1 / sqrt(2 * beta)
    d1, d2 = (-sqrt(3) * x + y) * factor, (-sqrt(3) * x - y) * factor
    return (2 + np.exp(d1) + np.exp(d2)) ** -2


# Integrate the Gaussian over [-6,6]^2 with the midpoint rule.
grid = (np.arange(480) - 239.5) / 40
X, Y = grid[None, :], grid[:, None]
probability = np.exp(-(X ** 2 + Y ** 2) / 2)


def moments(beta):
    weighted = probability * weight(X, Y, beta)
    total = weighted.sum()
    return float((weighted * X**2).sum() / total), float((weighted * Y**2).sum() / total)


def cloud(n):
    for i in range(n):
        radius = sqrt(-2 * log(1 - (i + 0.5) / n))
        theta = i * pi * (3 - sqrt(5))
        yield radius * cos(theta), radius * sin(theta)


points = np.array(list(cloud(650)))


def tint(w):
    # Piecewise linear scale with the flat-softmax weight 1/16 at teal.
    values = (0, 1 / 16, 1 / 4)
    colors = [(48, 71, 95), (73, 219, 202), (255, 202, 98)]
    return tuple(round(float(np.interp(w, values, ch))) for ch in zip(*colors))


def scatter(beta):
    cx, cy = 197, 217
    for radius in (42, 84, 126):
        draw.ellipse([xy(cx - radius, cy - radius), xy(cx + radius, cy + radius)],
                     outline="#1E374E", width=SCALE)
    line([(cx - 160, cy), (cx + 157, cy)])
    line([(cx, cy - 142), (cx, cy + 141)])
    weights = weight(points[:, 0], points[:, 1], beta)
    for (x, y), w in zip(points, weights):
        dot(cx + 41 * x, cy - 41 * y, 1.65 + 4.2 * w, tint(w))
    for sign in (-1, 1):
        for d in range(0, 153, 10):
            line([(cx + k / 2, cy + sign * sqrt(3) * k / 2)
                  for k in (d, d + 6)], TEXT, 1.4)
    draw.arc([xy(cx - 118, cy - 118), xy(cx + 118, cy + 118)],
             -60, 60, fill=TEXT, width=3)
    box(293, 202, 354, 232, NAVY, 8)
    label(323, 216, "120°", 19, TEXT, "bold")
    label(cx, 382, "Noise in two rotated coordinates", 17, MUTED)


def statistics(beta):
    x, y = moments(beta)
    label(403, 103, "Weighted mean square", 21, TEXT, "bold", "lm")
    left, unit = 405, 224
    for v, name, level, color in [(x, "Horizontal", 146, GOLD), (y, "Vertical", 226, TEAL)]:
        label(left, level, name, 18, color, "bold", "lm")
        label(803, level, f"{v:.3f}", 20, color, "mono", "rm")
        box(left, level + 19, 802, level + 36, GRID, 6)
        box(left, level + 19, left + unit * v, level + 36, color, 6)
        line([(left + unit, level + 14), (left + unit, level + 41)], TEXT, 2)
    label(left + unit, 288, "1  ·  unweighted", 16, MUTED)
    line([(403, 314), (805, 314)])
    label(403, 346, "Point weight", 17, TEXT, "bold", "lm")
    for j in range(238):
        line([(555 + j, 341), (555 + j, 352)], tint(j / (4 * 237)), 1.5)
    for x, name in [(555, "0"), (614, "1/16"), (792, "1/4")]:
        label(x, 375, name, 16, MUTED, "mono")


def frame(phase):
    global draw
    canvas = Image.new("RGB", (WIDTH * SCALE, HEIGHT * SCALE), NAVY)
    draw = ImageDraw.Draw(canvas)
    beta = 10 ** (-0.5 - 2.5 * cos(2 * pi * phase))
    label(29, 34, "Which direction gets more weight?", 23, TEXT, "bold", "lm")
    label(804, 35, f"SNR  β = {beta:7.3f}", 21, TEAL, "mono", "rm")
    line([(30, 65), (810, 65)])
    scatter(beta)
    statistics(beta)

    return canvas.resize((WIDTH, HEIGHT), Image.Resampling.LANCZOS)


def main():
    # In the low-SNR limit the two conditional moments are 1 +/- 3 sqrt(3)/(4 pi).
    shift = 3 * sqrt(3) / (4 * pi)
    low, high = moments(0.001), moments(100)
    assert abs(low[0] - 1 - shift) < 0.035 and abs(low[1] - 1 + shift) < 0.035
    assert max(abs(v - 1) for v in high) < 0.015
    # A shared palette keeps lettering stable across the entire loop.
    samples = [frame(i / 8) for i in range(5)]
    strip = Image.new("RGB", (WIDTH, HEIGHT * len(samples)))
    for i, sample in enumerate(samples):
        strip.paste(sample, (0, i * HEIGHT))
    palette = strip.quantize(colors=192)
    count = 84
    frames = [frame(i / count).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(count)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=80, loop=0, disposal=1)


if __name__ == "__main__":
    main()
