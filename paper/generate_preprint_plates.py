#!/usr/bin/env python3
"""Generate the eight seamlessly integrated Dense-Plates vector plates for the
hyperfactor-ipr preprint.

Usage: python3 generate_preprint_plates.py [output_directory]

Standard library only. Source and SVG output are pure ASCII: typographic
glyphs are written as escapes here and as numeric entities in the SVG files.
Zero text paint-order/stroke attributes are emitted so Chromium PDF export
contains zero duplicate invisible text glyphs.
"""

import math
import os
import re
import sys
from html import escape

# ---------------------------------------------------------------- palette
# SURFACE matches the crisp white interior page (#FFFFFF) so plates blend
# seamlessly into the page while preserving the warm archival plate field.
SURFACE = "#FFFFFF"
FIELD = "#EFE9D9"
PANEL = "#F8F4EA"
PANEL_ALT = "#EBE3D0"
INK = "#1C1A16"
INK_2 = "#292720"
INK_3 = "#3A362C"
SAND = "#C6BEAA"
SAND_DEEP = "#AFA58E"
GRID = "#D4CCB7"
MUTED = "#645F55"
MOSS = "#2F4F45"
SAGE = "#557A68"
BLUE = "#2B5591"
UMBER = "#7D6A3E"
OCHRE = "#AA7323"
RUST = "#9E4238"

# ------------------------------------------------------------- typography
SERIF = ("'TeX Gyre Pagella','P052','Palatino Linotype',Palatino,"
         "Georgia,'Liberation Serif',serif")
MONO = "'Noto Sans Mono','Liberation Mono','DejaVu Sans Mono',monospace"
TIMES = "\u00d7"
GE = "\u2265"
LE = "\u2264"
IN = "\u2208"
DOT = "\u00b7"
RHO = "\u03c1"
SIGMA = "\u03c3"
MINUS = "\u2212"

# ---------------------------------------------------------------- geometry
WIDTH, HEIGHT = 960, 560
LEFT, RIGHT = 34, 926
BODY_TOP, BODY_BOTTOM = 114, 504
HALF_L = (34, 470)
HALF_R = (490, 926)


def num(value):
    """Format a coordinate with at most two decimals."""
    out = "%.2f" % value
    return out.rstrip("0").rstrip(".") if "." in out else out


def rich(text):
    """Escape text and turn ^{...} into a raised tspan."""
    parts = re.split(r"\^\{([^}]*)\}", text)
    out = []
    for i, part in enumerate(parts):
        if i % 2:
            out.append('<tspan dy="-0.42em" font-size="72%%">%s</tspan>'
                       % escape(part))
        elif i and part:
            out.append('<tspan dy="0.3024em">%s</tspan>' % escape(part))
        else:
            out.append(escape(part))
    return "".join(out)


class Plate:
    """One 960 x 560 integrated archival plate with double-hairline frame."""

    def __init__(self, numeral, kicker, title, subtitle, desc):
        self.items = []
        plain = re.sub(r"\^\{([^}]*)\}", r"^\1", title)
        self.head = (
            '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 560" '
            'width="960" height="560" role="img" font-family="%s">\n'
            "<title>plate %s. %s</title>\n<desc>%s</desc>"
            % (SERIF, numeral, escape(plain), escape(desc)))
        # Seamless page-ground outer field
        self.rect(0, 0, WIDTH, HEIGHT, SURFACE)
        # Integrated warm plate field with crisp double-hairline engraving rule
        self.rect(8, 8, 944, 544, FIELD, INK_2, 1.25)
        self.rect(13, 13, 934, 534, "none", UMBER, 0.55)
        # Subtle architectural corner ornaments
        for cx, cy, dx, dy in (
            (13, 13, 12, 12), (947, 13, -12, 12),
            (13, 547, 12, -12), (947, 547, -12, -12),
        ):
            self.path("M%s %sL%s %sM%s %sL%s %s" % (
                num(cx), num(cy + dy), num(cx), num(cy),
                num(cx), num(cy), num(cx + dx), num(cy)), INK_2, 1.4)
        # Plate header
        self.text(LEFT, 39, kicker, 11.2, MOSS, weight=700, spacing=0.7)
        self.text(RIGHT, 39, "plate %s" % numeral.lower(), 11.2, UMBER, "end",
                  weight=700, spacing=0.7)
        self.text(LEFT, 66, title, 20.5, INK, weight=700)
        self.line(LEFT, 77, RIGHT, 77, INK_2, 0.75)
        self.line(LEFT, 79.5, RIGHT, 79.5, SAND_DEEP, 0.45)
        self.text(LEFT, 98, subtitle, 13.2, INK_3, style="italic")
        # Subtle archival footer
        self.line(LEFT, 515, RIGHT, 515, SAND, 0.5)
        self.text(WIDTH / 2, 533,
                  "aquarius lab  %s  merlin numa  %s  plate %s"
                  % (DOT, DOT, numeral.lower()),
                  10.8, MUTED, "middle", weight=600, spacing=0.6)

    def add(self, markup):
        self.items.append(markup)

    def text(self, x, y, value, size=13, fill=INK, anchor="start", weight=400,
             style="normal", mono=False, spacing=0):
        attrs = 'x="%s" y="%s" font-size="%s" fill="%s"' % (
            num(x), num(y), num(size), fill)
        if anchor != "start":
            attrs += ' text-anchor="%s"' % anchor
        if weight != 400:
            attrs += ' font-weight="%d"' % weight
        if style != "normal":
            attrs += ' font-style="%s"' % style
        if mono:
            attrs += ' font-family="%s"' % MONO
        if spacing:
            attrs += ' letter-spacing="%s"' % num(spacing)
        self.add('<text %s xml:space="preserve">%s</text>'
                 % (attrs, rich(value)))

    def rect(self, x, y, w, h, fill="none", stroke=None, sw=0.8, rx=0,
             opacity=None):
        attrs = 'x="%s" y="%s" width="%s" height="%s" fill="%s"' % (
            num(x), num(y), num(w), num(h), fill)
        if stroke:
            attrs += ' stroke="%s" stroke-width="%s"' % (stroke, num(sw))
        if rx:
            attrs += ' rx="%s"' % num(rx)
        if opacity is not None:
            attrs += ' opacity="%s"' % num(opacity)
        self.add("<rect %s/>" % attrs)

    def line(self, x1, y1, x2, y2, stroke=SAND, sw=0.8, dash=None):
        self.path("M%s %sL%s %s" % (num(x1), num(y1), num(x2), num(y2)),
                  stroke, sw, dash=dash)

    def path(self, d, stroke="none", sw=1.0, fill="none", dash=None,
             opacity=None):
        attrs = 'd="%s" fill="%s"' % (d, fill)
        if stroke != "none":
            attrs += ' stroke="%s" stroke-width="%s"' % (stroke, num(sw))
        if dash:
            attrs += ' stroke-dasharray="%s"' % dash
        if opacity is not None:
            attrs += ' opacity="%s"' % num(opacity)
        self.add("<path %s/>" % attrs)

    def polygon(self, points, fill="none", stroke="none", sw=0.8, opacity=None):
        d = "M" + "L".join("%s %s" % (num(x), num(y)) for x, y in points) + "Z"
        self.path(d, stroke, sw, fill, opacity=opacity)

    def circle(self, x, y, r, fill="none", stroke="none", sw=1.0, opacity=None):
        attrs = 'cx="%s" cy="%s" r="%s" fill="%s"' % (
            num(x), num(y), num(r), fill)
        if stroke != "none":
            attrs += ' stroke="%s" stroke-width="%s"' % (stroke, num(sw))
        if opacity is not None:
            attrs += ' opacity="%s"' % num(opacity)
        self.add("<circle %s/>" % attrs)

    def arrow(self, points, stroke=INK_2, sw=1.2, both=False):
        pts = [list(p) for p in points]
        heads = [(pts[-2], pts[-1])]
        if both:
            heads.append((pts[1], pts[0]))
        for tail, tip in heads:
            dx, dy = tip[0] - tail[0], tip[1] - tail[1]
            size = math.hypot(dx, dy)
            ux, uy = dx / size, dy / size
            bx, by = tip[0] - 8 * ux, tip[1] - 8 * uy
            self.polygon([tuple(tip), (bx - 3.5 * uy, by + 3.5 * ux),
                          (bx + 3.5 * uy, by - 3.5 * ux)], stroke)
            tip[0], tip[1] = tip[0] - 7 * ux, tip[1] - 7 * uy
        self.path("M" + "L".join("%s %s" % (num(x), num(y)) for x, y in pts),
                  stroke, sw)

    def panel(self, x1, x2, heading):
        self.rect(x1, BODY_TOP, x2 - x1, BODY_BOTTOM - BODY_TOP,
                  PANEL, SAND_DEEP, 0.85, rx=2)
        # Subtle top accent bar for clean panel hierarchy
        self.line(x1, BODY_TOP, x2, BODY_TOP, UMBER, 1.4)
        self.text(x1 + 15, BODY_TOP + 22, heading, 13.5, INK, weight=700)

    def bar(self, x, y, length, thick, fill):
        if length < 1.5:
            length = 1.5
        r = min(2.5, length / 2)
        self.path("M%s %sh%sq%s 0 %s %sv%sq0 %s %s %sh%sz" % (
            num(x), num(y), num(length - r), num(r), num(r), num(r),
            num(thick - 2 * r), num(r), num(-r), num(r), num(-(length - r))),
            fill=fill)

    def bar_value(self, x, y, length, thick, value, inside=False):
        base = y + thick / 2 + 4.4
        if inside:
            self.text(x + length - 9, base, value, 12.5, PANEL, "end", 700)
        else:
            self.text(x + length + 8, base, value, 12.5, INK, weight=700)

    def write(self, directory, name):
        doc = "\n".join([self.head] + self.items + ["</svg>", ""])
        target = os.path.join(directory, name)
        with open(target, "wb") as handle:
            handle.write(doc.encode("ascii", "xmlcharrefreplace"))
        return target


# ---------------------------------------------------------------- PLATE I
PYramID = [
    ("L0", "16.0 KiB L1d", ["16,384 sector bytes"], 118, 158, 8, 4),
    ("L1", "1.00 MiB L2", ["1,048,576 sub-sectors", "and dirty cones"],
     160, 272, 16, 8),
    ("L2", "128 B registers", ["k_active %s 16" % LE, "sparse n2 window",
                               "+ n3a vacuum skip"], 202, 386, 24, 8),
]
SLAB_H, SLAB_SKEW = 60, 26
SPARSE_CELLS = [(3, 1), (4, 1), (8, 2), (9, 2), (9, 3), (10, 3), (13, 4),
                (14, 4), (14, 5), (18, 2), (19, 2), (5, 5), (6, 5), (6, 6),
                (20, 6), (17, 6)]


def slab_point(cx, top, width, u, v):
    x = cx - (width + SLAB_SKEW) / 2 + u * width + (1 - v) * SLAB_SKEW
    return x, top + v * SLAB_H


def draw_slab(p, cx, spec, hot, sparse):
    _, _, _, width, top, cols, rows = spec

    def cell(c, r):
        return [slab_point(cx, top, width, a / cols, b / rows) for a, b in
                ((c, r), (c + 1, r), (c + 1, r + 1), (c, r + 1))]

    outline = [slab_point(cx, top, width, u, v)
               for u, v in ((0, 0), (1, 0), (1, 1), (0, 1))]
    # Subtle physical extruded thickness below the front/right edge of each stratum
    extrude = 5.0
    front_edge = [
        outline[3], outline[2],
        (outline[2][0], outline[2][1] + extrude),
        (outline[3][0], outline[3][1] + extrude),
    ]
    right_edge = [
        outline[2], outline[1],
        (outline[1][0], outline[1][1] + extrude),
        (outline[2][0], outline[2][1] + extrude),
    ]
    p.polygon(front_edge, PANEL_ALT, INK_2, 0.7)
    p.polygon(right_edge, SAND, INK_2, 0.7)
    p.polygon(outline, FIELD)

    if sparse:
        for c, r in SPARSE_CELLS:
            p.polygon(cell(c, r), MOSS)
    else:
        for r in range(rows):
            for c in range(cols):
                du = (c + 0.5) / cols - (hot[0] + 0.5) / cols
                dv = (r + 0.5) / rows - (hot[1] + 0.5) / rows
                heat = math.exp(-(du * du * 9 + dv * dv * 5))
                heat *= 0.72 + 0.28 * math.cos(c * 2.1 + r * 1.3) ** 2
                if heat > 0.12:
                    p.polygon(cell(c, r), OCHRE, opacity=0.82 * heat)
    d = ""
    for c in range(1, cols):
        a, b = (slab_point(cx, top, width, c / cols, v) for v in (0, 1))
        d += "M%s %sL%s %s" % (num(a[0]), num(a[1]), num(b[0]), num(b[1]))
    for r in range(1, rows):
        a, b = (slab_point(cx, top, width, u, r / rows) for u in (0, 1))
        d += "M%s %sL%s %s" % (num(a[0]), num(a[1]), num(b[0]), num(b[1]))
    p.path(d, SAND_DEEP, 0.5)
    p.polygon(outline, "none", INK_2, 1.05)
    if not sparse:
        p.polygon(cell(*hot), OCHRE, INK, 1.45)
    return cell(*hot)


def plate_hierarchy():
    p = Plate(
        "I", "HYPERFACTORED-ipr  %s  ADDRESSING" % DOT,
        "bijective virtual addressing & 3-level heat-map pyramid",
        "Each draw index maps bijectively to one address, refines through three "
        "memory tiers, and reads one shared master slab.",
        "Left to right: linear draw index through softdeck and softwarp, a "
        "three-level heat-map pyramid, and the n4 master slab with n5 undo.")

    # Left Panel: Address source
    x1, x2 = 34, 226
    mid = (x1 + x2) / 2
    p.panel(x1, x2, "Address source")
    p.text(mid, 166, "Linear draw index", 12.8, INK_2, "middle")
    p.text(mid, 187, "u %s [0, M)" % IN, 13.5, BLUE, "middle", 700, mono=True)
    order = [4, 1, 6, 3, 0, 7, 2, 5]
    xs = [x1 + 26 + i * 20 for i in range(8)]
    # Subtle shaded bijection box
    p.rect(x1 + 14, 200, x2 - x1 - 28, 90, FIELD, SAND, 0.65, rx=2)
    for i, j in enumerate(order):
        p.path("M%s 212C%s 246 %s 244 %s 278" % (
            num(xs[i]), num(xs[i]), num(xs[j]), num(xs[j])),
            BLUE, 1.15 if i % 2 == 0 else 0.85,
            opacity=0.95 if i % 2 == 0 else 0.68)
    for x in xs:
        p.circle(x, 211, 3.2, PANEL, BLUE, 1.3)
        p.circle(x, 279, 3.2, BLUE)
    p.text(mid, 311, "softdeck / softwarp", 14.5, INK, "middle", 700)
    p.text(mid, 330, "9.12 KiB L1d (9,336 B)", 12.2, BLUE, "middle", 700)
    p.line(x1 + 15, 344, x2 - 15, 344, SAND_DEEP, 0.6)
    facts = [("0", "dups"), ("0*", "retries"), (GE + " 5%", "global floor")]
    for i, (value, label) in enumerate(facts):
        y = 372 + i * 27
        p.text(x1 + 68, y, value, 13.8, MOSS if i < 2 else UMBER, "end", 700)
        p.text(x1 + 78, y, label, 12.8, INK_2)
    p.line(x1 + 15, 443, x2 - 15, 443, SAND_DEEP, 0.6)
    p.text(mid, 464, "*0 retries on smooth", 11.6, MUTED, "middle",
           style="italic")
    p.text(mid, 480, "factored capacities", 11.6, MUTED, "middle", style="italic")

    # Center Panel: 3-level heat-map pyramid
    x1, x2 = 256, 664
    cx = 382
    p.panel(x1, x2, "3-level heat-map pyramid")
    hot_cells = [(5, 1), (10, 4), (9, 2)]
    corners = []
    for i, spec in enumerate(PYramID):
        if corners:
            width, top = spec[3], spec[4]
            left = slab_point(cx, top, width, 0, 0)
            right = slab_point(cx, top, width, 1, 0)
            # Subtle translucent zoom cone between levels
            p.polygon([corners[3], corners[2], right, left], OCHRE,
                      opacity=0.09)
            p.line(corners[3][0], corners[3][1], left[0], left[1], OCHRE, 0.95,
                   "3 3")
            p.line(corners[2][0], corners[2][1], right[0], right[1], OCHRE,
                   0.95, "3 3")
        corners = draw_slab(p, cx, spec, hot_cells[i], i == 2)
    for name, size, details, _, top, _, _ in PYramID:
        y = top + 14
        p.rect(506, y - 13, 28, 18, PANEL_ALT, UMBER, 0.65, rx=2)
        p.text(520, y, name, 12.5, INK, "middle", 700)
        p.text(542, y, size, 13, UMBER, weight=700)
        for k, detail in enumerate(details):
            p.text(508, y + 20 + k * 17, detail, 12.6, INK_2)
    p.text(x1 + 15, 485, "Schematic slabs, synthetic heat, and n4 tiers.",
           11.8, MUTED, style="italic")

    # Right Panel: Shared state
    x1, x2 = 694, 926
    mid = (x1 + x2) / 2
    p.panel(x1, x2, "Shared state")
    p.rect(x1 + 12, 152, 208, 190, FIELD, BLUE, 1.15, rx=2)
    p.text(mid, 175, "n4 master slab", 14.5, INK, "middle", 700)
    p.text(mid, 193, "shared, immutable", 12.5, INK_3, "middle",
           style="italic")
    steps = [("128 KiB", 14), ("11.92 MiB", 34), ("119.2 MiB", 62)]
    centers = [x1 + 48, x1 + 114, x1 + 183]
    for i, (label, height) in enumerate(steps):
        p.rect(centers[i] - 14, 284 - height, 28, height, BLUE, rx=1.5)
        p.text(centers[i], 302, label, 11.2, INK, "middle", weight=600)
        if i < 2:
            p.arrow([(centers[i] + 20, 277), (centers[i + 1] - 19, 277)],
                    MUTED, 0.9)
    p.text(mid, 327, "0 B full-slab copies", 12.8, BLUE, "middle", 700)
    p.arrow([(mid, 345), (mid, 395)], INK_2, 1.35, both=True)
    p.text(mid + 12, 374, "paired", 12.5, INK_3, style="italic")
    p.rect(x1 + 12, 398, 208, 92, FIELD, MOSS, 1.15, rx=2)
    p.text(mid, 422, "Sparse n5 xor undo", 14.2, INK, "middle", 700)
    p.text(mid, 444, LE + " 128 B delta log", 13.2, MOSS, "middle", 700)
    p.text(mid, 469, "memcmp == 0", 12.6, INK_2, "middle", mono=True)

    p.arrow([(229, 310), (253, 310)], INK_2, 1.55)
    p.arrow([(667, 310), (691, 310)], INK_2, 1.55)
    return p


# --------------------------------------------------------------- PLATE II
ORACLE_BITS = 850.41
ABLATIONS = [
    ("plus_pareto_qd_archive", 40.57, "", UMBER),
    ("flat_random_10_256", 70.69, "93.66 ms", UMBER),
    ("plus_softwarp_contextual", 124.69, "", UMBER),
    ("plus_bijective_zoom (16L)", 152.29, "", RUST),
    ("plus_homotopy_continuation", 203.91, "", UMBER),
    ("full_hyperfactored_ipr", 809.59, "", MOSS),
]


def plate_ipr():
    p = Plate(
        "II", "HYPERFACTORED-ipr  %s  SEARCH" % DOT,
        "iterative prehistory repositioning (ipr) & 10^{256} Entropy Collapse",
        "Forward and backward searches meet at a zero-message blackboard; "
        "a monotonic gate commits gains or unwinds bit-identically.",
        "Left: the ipr loop. Right: bits collapsed by six ablations on the "
        "850.41-bit oracle; the full method collapses 809.59 bits.")

    x1, x2 = HALF_L
    mid = (x1 + x2) / 2
    p.panel(x1, x2, "Bidirectional loop")
    axis_y = 230
    ball_x, front_x = 128, 378

    # Soft translucent concentric prehistory ball
    p.circle(ball_x, axis_y, 44, UMBER, "none", opacity=0.09)
    for radius in (44, 31, 18):
        p.circle(ball_x, axis_y, radius, "none", UMBER,
                 1.5 if radius == 44 else 0.85)
    p.circle(ball_x, axis_y, 4.2, UMBER)
    p.text(ball_x, 161, "Backward", 12.8, INK, "middle", 700)
    p.text(ball_x, 177, "prehistory ball", 12.8, INK, "middle", 700)
    p.text(ball_x, 294, "t < 0", 12.5, UMBER, "middle", 700, mono=True)

    # Soft translucent forward frontier cone
    apex = front_x + 40
    dx74, dy74 = 74 * math.cos(0.62), 74 * math.sin(0.62)
    p.path("M%s %sL%s %sA74 74 0 0 0 %s %sZ" % (
        num(apex), num(axis_y),
        num(apex - dx74), num(axis_y - dy74),
        num(apex - dx74), num(axis_y + dy74)),
        "none", 0, BLUE, opacity=0.09)
    for radius in (30, 52, 74):
        dx, dy = radius * math.cos(0.62), radius * math.sin(0.62)
        p.path("M%s %sA%d %d 0 0 0 %s %s" % (
            num(apex - dx), num(axis_y - dy), radius, radius,
            num(apex - dx), num(axis_y + dy)), BLUE,
            1.5 if radius == 74 else 0.85)
    p.circle(apex, axis_y, 4.2, BLUE)
    for sign in (-1, 1):
        p.line(apex, axis_y, apex - dx74, axis_y + sign * dy74, BLUE, 0.85)
    p.text(front_x, 161, "Forward", 12.8, INK, "middle", 700)
    p.text(front_x, 177, "frontier", 12.8, INK, "middle", 700)
    p.text(front_x, 294, "t %s 0" % GE, 12.5, BLUE, "middle", 700, mono=True)

    # Center Shared Blackboard
    p.rect(mid - 39, 187, 78, 86, INK_2, UMBER, 0.9, rx=3)
    p.text(mid, 211, "Shared", 12.4, PANEL, "middle", 700)
    p.text(mid, 227, "Blackboard", 12.4, PANEL, "middle", 700)
    p.text(mid, 246, "+ Ribbon", 11.4, GRID, "middle")
    p.text(mid, 262, "0 msgs", 11.4, GRID, "middle")
    p.arrow([(ball_x + 48, axis_y), (mid - 42, axis_y)], UMBER, 1.45, both=True)
    p.arrow([(apex - 78, axis_y), (mid + 42, axis_y)], BLUE, 1.45, both=True)

    p.arrow([(mid, 276), (mid, 309)], INK_2, 1.4)
    gate_y = 358
    p.polygon([(mid, gate_y - 47), (mid + 100, gate_y), (mid, gate_y + 47),
               (mid - 100, gate_y)], FIELD, INK_2, 1.25)
    p.text(mid, gate_y - 11, "Strict monotonic", 12.2, INK, "middle", 700)
    p.text(mid, gate_y + 5, "commit gate", 12.2, INK, "middle", 700)
    p.text(mid, gate_y + 21, "(0 regress + Brent)", 10.6, MUTED, "middle")

    left_box, right_box = 128, 378
    for box_x, color, lines in (
            (left_box, MOSS, ("Commit n2 delta", "update quotas/box")),
            (right_box, RUST, ("n5 xor unwind", LE + " 128 B (memcmp=0)"))):
        p.rect(box_x - 67, 426, 134, 52, FIELD, color, 1.35, rx=2.5)
        p.text(box_x, 448, lines[0], 12.4, INK, "middle", 700)
        p.text(box_x, 466, lines[1], 11.2, color, "middle", 700)
    p.arrow([(mid - 102, gate_y), (left_box, gate_y), (left_box, 423)],
            MOSS, 1.45)
    p.arrow([(mid + 102, gate_y), (right_box, gate_y), (right_box, 423)],
            RUST, 1.45)
    p.text(left_box + 8, 406, "accept", 11.8, MOSS, style="italic")
    p.text(right_box - 8, 406, "reject / regress", 11.8, RUST, "end",
           style="italic")
    # Return paths to shared n4 anchor cycle
    p.arrow([(left_box, 478), (left_box, 493), (50, 493), (50, 146),
             (mid, 146), (mid, 184)], MUTED, 1.0)
    p.arrow([(right_box, 478), (right_box, 493), (454, 493), (454, 146),
             (mid, 146)], MUTED, 1.0)
    p.text(x2 - 15, BODY_TOP + 22, "returns to shared n4 anchor", 11.2, MUTED,
           "end", style="italic")

    # Right Panel: Six ablations
    x1, x2 = HALF_R
    p.panel(x1, x2, "Six ablations, bits collapsed")
    p.text(x2 - 15, BODY_TOP + 22, "131K evals, 32 rounds", 11.6, MUTED, "end",
           style="italic")
    ax, aw = x1 + 16, 396
    scale = aw / ORACLE_BITS
    top, bottom = 170, 474
    for tick in (0, 200, 400, 600, 800):
        x = ax + tick * scale
        p.line(x, top, x, bottom, GRID, 0.7)
        p.text(x, bottom + 16, str(tick), 11.6, MUTED, "middle")
    ox = ax + ORACLE_BITS * scale
    p.line(ox, top - 4, ox, bottom, INK_2, 1.15, "4 3")
    p.text(ox + 2, 160, "oracle 850.41 bits (10^{256})", 11.6, INK_2, "end",
           weight=600)

    for i, (name, bits, note, color) in enumerate(ABLATIONS):
        y = 175 + i * 49.5
        length = bits * scale
        full = name.startswith("full_")
        if full:
            p.rect(ax - 5, y - 4, aw + 10, 44, MOSS, "none", opacity=0.08, rx=2)
        p.text(ax + 3, y + 11, name, 12.0, INK, weight=700 if full else 400,
               mono=True)
        p.bar(ax, y + 17, length, 18.5, color)
        value = "%.2f" % bits
        if full:
            value += " bits (95.2% log-vol)"
        elif note:
            value += "  (%s)" % note
        p.bar_value(ax, y + 17, length, 18.5, value, inside=full)
        if full:
            p.text(ox - 6, y + 11, "48.41 ms %s 0 dups %s 0 inv errs"
                   % (DOT, DOT), 11.4, MOSS, "end", 700)
        if color == RUST:
            tip = ax + length + 58
            p.line(tip, y + 26, tip + 24, y + 26, RUST, 1.15)
            p.rect(tip + 24, y + 13, 178, 26, FIELD, RUST, 1.05, rx=2)
            p.text(tip + 113, y + 30.2, "2^{%s32} joint-zoom cliff" % MINUS,
                   12.4, RUST, "middle", 700)
    p.line(ax, top, ax, bottom, INK_2, 1.05)
    return p


# -------------------------------------------------------------- PLATE III
SCOUTS = [16, 64, 256, 1024]
FUNNEL_SERIES = [
    ("0.97", "n4 slab proxy", MOSS, [4.70, 10.59, 18.27, 25.64], -11),
    ("0.92", "low-precision proxy", BLUE, [3.02, 5.71, 9.18, 11.35], 20),
]
TUNNELS = [
    ("t-n4 coarse stratum", 1.98, "1.98", "2,072 B vs 4 KiB", BLUE),
    ("n3a vacuum skip (gpu)", 5.60, "5.60", "90% vacuum", OCHRE),
    ("n3a vacuum skip (cpu)", 10.32, "10.32", "89.8% vac + L1d", OCHRE),
    ("t-n2 sparse xor", 468.11, "468.11", "280 B vs 128 KiB", BLUE),
    ("Scalar D2H tunnel", 2048, "2,048", "16 B vs 32 KiB", BLUE),
    ("hwm1 10M stream", 113636, "113,636", "1,408 B vs 160 MB", BLUE),
]


def log_axis(p, ax, aw, top, bottom, lo, hi):
    for power in range(lo, hi + 1):
        x = ax + (power - lo) * aw / (hi - lo)
        p.line(x, top, x, bottom, GRID, 0.7)
        p.text(x, bottom + 17, "10^{%d}" % power, 11.6, MUTED, "middle")
    return lambda value: (math.log10(value) - lo) * aw / (hi - lo)


def plate_merlin():
    p = Plate(
        "IV", "hyperfactor-ipr  %s  verification and transport" % DOT,
        "merlin funnel observed stopping & merlin tunnel transport",
        "Modeled FLOP savings grow across tested Tier-3 scout counts; "
        "merlin tunnels cut wire bytes and n3a skips inactive tiles.",
        "Left: modeled speedup versus full exact verification for two proxy "
        "correlations. Right: byte cuts and n3a elapsed-time speedups on a log10 axis.")

    # Left Panel: merlin funnel speedup curves
    x1, x2 = HALF_L
    p.panel(x1, x2, "Funnel speedup vs full exact verification")
    left, right, top, bottom = 82, 438, 206, 424
    for i, (rho, proxy, color, _, _) in enumerate(FUNNEL_SERIES):
        y = 163 + i * 20
        p.line(x1 + 16, y - 4, x1 + 42, y - 4, color, 2.3)
        p.circle(x1 + 29, y - 4, 4, color if i == 0 else PANEL, color, 1.8)
        p.text(x1 + 52, y, "%s = %s (%s)" % (RHO, rho, proxy), 12.6, INK,
               weight=600 if i == 0 else 400)
    for tick in range(0, 29, 4):
        y = bottom - tick * (bottom - top) / 28.0
        p.line(left, y, right, y, INK_2 if tick == 0 else GRID,
               1.05 if tick == 0 else 0.7)
        p.text(left - 8, y + 4, "%d%s" % (tick, TIMES), 11.6, MUTED, "end")
    xs = [left + 32 + i * (right - left - 64) / 3.0 for i in range(4)]
    for x, scouts in zip(xs, SCOUTS):
        p.line(x, bottom, x, bottom + 5, INK_2, 0.9)
        p.text(x, bottom + 19, str(scouts), 11.6, MUTED, "middle")
    p.text((left + right) / 2, bottom + 38,
           "Tier-3 scout count N_scout (log2 spacing)", 11.8, INK_2, "middle")

    # Soft translucent fill under curves for clear visual comparison
    for _, _, color, values, _ in FUNNEL_SERIES:
        ys = [bottom - v * (bottom - top) / 28.0 for v in values]
        poly = [(xs[0], bottom)] + list(zip(xs, ys)) + [(xs[-1], bottom)]
        p.polygon(poly, color, opacity=0.075)

    for _, _, color, values, offset in FUNNEL_SERIES:
        ys = [bottom - v * (bottom - top) / 28.0 for v in values]
        p.path("M" + "L".join("%s %s" % (num(x), num(y))
                              for x, y in zip(xs, ys)), color, 2.3)
        for x, y, value in zip(xs, ys, values):
            p.circle(x, y, 6.0, PANEL)
            p.circle(x, y, 4.0, color if offset < 0 else PANEL, color, 1.85)
            shift = -6 if offset < 0 else 4
            p.text(x + shift, y + offset, "%.2f%s" % (value, TIMES), 11.8,
                   color, "middle", 700)

    p.rect(x1 + 14, 474, x2 - x1 - 28, 22, FIELD, SAND, 0.6, rx=2)
    p.text((x1 + x2) / 2, 489,
           "miss %s 0.010 (8 shown; 12/12 full grid); %s 20%% Tier-3 reserve"
           % (LE, GE), 11.2, MOSS, "middle", weight=600, style="italic")

    # Right Panel: merlin tunnel byte cuts & n3a elapsed-time speedups
    x1, x2 = HALF_R
    p.panel(x1, x2, "Byte cuts and timed speedups, log10")
    ax, aw, top, bottom = x1 + 16, 396, 184, 474
    p.rect(ax, 154, 11, 11, BLUE, rx=1.5)
    p.text(ax + 17, 164, "merlin tunnel bytes cut", 11.8, INK_2)
    p.rect(ax + 206, 154, 11, 11, OCHRE, rx=1.5)
    p.text(ax + 223, 164, "n3a elapsed-time speedup", 11.8, INK_2)
    scale = log_axis(p, ax, aw, top, bottom, 0, 6)
    for i, (name, factor, shown, detail, color) in enumerate(TUNNELS):
        y = 187 + i * 47.8
        if i % 2 == 1:
            p.rect(ax, y - 2, aw, 42, FIELD, "none", opacity=0.55)
        length = scale(factor)
        p.text(ax + 3, y + 11, name, 12.6, INK, weight=600 if factor > 1e5 else 400)
        p.text(ax + aw, y + 11, detail, 11.6, MUTED, "end")
        p.bar(ax, y + 17, length, 17.5, color)
        p.bar_value(ax, y + 17, length, 17.5, shown + TIMES,
                    inside=factor > 1e5)
    p.line(ax, top, ax, bottom, INK_2, 1.05)
    return p


# --------------------------------------------------------------- PLATE IV
ARMS = [
    ("B1  Frozen Code", 39847, "39,847", 25.6890, RUST),
    ("B2  Frozen Weights", 961, "961", 96.8625, UMBER),
    ("Joint Co-Evolution", 733, "733", 97.2045, MOSS),
]
THROUGHPUT = [
    ("Fused Pyramid Graph", 181.80),
    ("gpu merlin funnel", 65.39),
    ("Self-Healing (11.92 MiB)", 7.95),
    ("Joint Co-Evolve (119.2 MiB)", 5.10),
    ("Unified 4-Stage (receipt)", 3.58),
]


def plate_silicon():
    p = Plate(
        "V", "hyperfactor-ipr  %s  co-evolution and throughput" % DOT,
        "Joint Code+Weights Co-Evolution & Bare-Silicon Throughput",
        "In this 3-way A/B, joint optimization gives the lowest held-out MAE "
        "and highest 1-rect hypervolume; gpu rates measured on rtx 3070.",
        "Left: held-out Q8 MAE and 1-rectangle Pareto hypervolume for three arms. Right: "
        "rtx 3070 measured throughput across five benchmarks on a log10 axis.")

    # Left Panel: Controlled 3-way A/B
    x1, x2 = HALF_L
    p.panel(x1, x2, "Controlled 3-way A/B")
    ax, aw = x1 + 16, 212
    hx, hw = 312, 130
    top, bottom = 186, 354
    p.text(ax, 164, "Held-out Q8 MAE", 12.6, INK, weight=700)
    p.text(ax, 179, "log10, lower is better", 11.5, MUTED, style="italic")
    p.text(hx, 164, "Pareto hypervolume", 12.6, INK, weight=700)
    p.text(hx, 179, "higher is better", 11.5, MUTED, style="italic")
    scale = log_axis(p, ax, aw, top, bottom, 2, 5)
    for tick in (0, 50, 100):
        x = hx + tick * hw / 100.0
        p.line(x, top, x, bottom, GRID, 0.7)
        p.text(x, bottom + 17, "%dM" % tick if tick else "0", 11.6, MUTED,
               "middle")
    for i, (name, mae, shown, volume, color) in enumerate(ARMS):
        y = 190 + i * 55
        joint = name.startswith("Joint")
        if joint:
            p.rect(ax - 4, y - 3, (hx + hw) - ax + 12, 47, MOSS, "none",
                   opacity=0.075, rx=2)
        p.text(ax + 3, y + 12, name, 12.6, INK, weight=700 if joint else 400)
        p.bar(ax, y + 19, scale(mae), 20, color)
        p.bar_value(ax, y + 19, scale(mae), 20, shown, inside=mae > 1e4)
        p.bar(hx, y + 19, volume * hw / 100.0, 20, color)
        p.bar_value(hx, y + 19, volume * hw / 100.0, 20, "%.2fM" % volume,
                    inside=volume > 50)
    p.line(ax, top, ax, bottom, INK_2, 1.05)
    p.line(hx, top, hx, bottom, INK_2, 1.05)
    p.line(ax, 386, x2 - 16, 386, SAND_DEEP, 0.65)
    p.text(ax + 62, 413, "54.4" + TIMES, 18.2, MOSS, "end", 700)
    p.text(ax + 70, 412, "B1/Joint MAE", 12.0, INK_2)
    p.text(ax + 242, 413, "23.7%", 18.2, MOSS, "end", 700)
    p.text(ax + 250, 412, "lower MAE vs B2 (+0.35% HV)", 11.2, INK_2)
    p.rect(ax, 434, x2 - x1 - 32, 52, FIELD, MOSS, 1.1, 3)
    p.path("M%s 460l6 7l12 -15" % num(ax + 18), MOSS, 2.3)
    p.text(ax + 48, 456, "0 anchor drift (192/192 exact)", 12.6, MOSS,
           weight=700)
    p.text(ax + 48, 474, "0 revact inv errs", 12.6, MOSS, weight=700)

    # Right Panel: rtx 3070 throughput
    x1, x2 = HALF_R
    p.panel(x1, x2, "rtx 3070 (sm_86) throughput")
    p.text(x2 - 15, BODY_TOP + 22, "Gevals/s, log10", 11.6, MUTED, "end",
           style="italic")
    ax, aw, top, bottom = x1 + 16, 396, 160, 420
    scale = log_axis(p, ax, aw, top, bottom, 0, 3)
    for i, (name, rate) in enumerate(THROUGHPUT):
        y = 164 + i * 51
        if i % 2 == 1:
            p.rect(ax, y - 2, aw, 44, FIELD, "none", opacity=0.55)
        p.text(ax + 3, y + 12, name, 12.6, INK, weight=700 if i == 0 else 400)
        p.bar(ax, y + 18, scale(rate), 19.5, MOSS if i == 0 else SAGE)
        p.bar_value(ax, y + 18, scale(rate), 19.5, "%.2f" % rate)
    p.line(ax, top, ax, bottom, INK_2, 1.05)
    p.rect(ax, 448, aw, 42, FIELD, SAND_DEEP, 0.7, rx=2)
    mid = (x1 + x2) / 2
    p.text(mid, 466, "0 fma  |  0 libm  |  0 sm_75 ldgsts", 12.0, INK_2,
           "middle", weight=600)
    p.text(mid, 483, "4-way gpu/cpu parity verified in receipts", 11.6, MUTED,
           "middle", style="italic")
    return p


# ---------------------------------------------------------------- PLATE V
NEST_N1 = [
    ("n1 (d=1)", 2.286, RUST),
    ("n1 (d=2)", 5.225, RUST),
    ("n1 (d=3)", 11.94, RUST),
    ("n1 (d=4)", 27.296, RUST),
    ("n2 (256 br)", 1.252, MOSS),
]
COMPANION_BADGES = [
    ("Pure Mathematics",
     "28 Andrews-Curtis families (8,959/8,967); 102 Miller-Schupp; TC=7 Keccak/Ascon"),
    ("gfmc Quantum Physics",
     "2.97-4.43x full gfmc speedup; >587x gpu formula-chunk; 9.30B active agents/s"),
    ("Codec Foundry (IR16)",
     "-47.1% to -76.2% held-out cuts; 0.86 ns O(1) tiles; 6.38 Gevals/s; NC-COMP-1 honest"),
    ("hologlyph-64 Optical",
     "87.51% Fejes Toth packing; 3.0 px blur; 128/128 tamper; 16 lean 4.37.1 theorems"),
    ("MoE / Genomics Scale",
     ">1,000x cold-expert I/O cut; 5.89 Gbp/s genomics in 18 MiB ram; 552.4x RCU obs"),
]


def plate_cross_domain():
    p = Plate(
        "VIII", "hyperfactor-ipr  %s  density and ecosystem" % DOT,
        "n1 vs n2 nesting density & cross-domain companion ecosystem",
        "Sparse n2 overlays avoid exponential (16/7)^d n1 blowup (204.5x denser at 256 branches) "
        "and generalize across five verified domains.",
        "Left: deterministic n1 byte-in-byte exponential memory overhead versus n2 copy-on-write "
        "overlay density at 256 branches. Right: five verified companion production domains.")

    # Left Panel: n1 Exponential Blowup vs n2 Sparse Copy-on-Write Density
    x1, x2 = HALF_L
    p.panel(x1, x2, "n1 exponential blowup vs n2 overlay factor")
    ax, aw = x1 + 98, 294
    top_n, bot_n = 166, 376
    for tick in (0, 5, 10, 15, 20, 25, 30):
        x = ax + tick * aw / 30.0
        p.line(x, top_n, x, bot_n, GRID if tick else INK_2, 1.0 if tick == 0 else 0.7)
        if tick % 10 == 0:
            p.text(x, bot_n + 16, "%d%s" % (tick, TIMES), 10.8, MUTED, "middle")
    p.text(ax + aw / 2, bot_n + 35, "Memory expansion factor relative to immutable n4 slab",
           11.0, INK_2, "middle")

    for i, (lbl, val, col) in enumerate(NEST_N1):
        y = 178 + i * 38
        length = val * aw / 30.0
        p.text(ax - 8, y + 15, lbl, 11.6, INK, "end",
               weight=700 if col == MOSS else 400)
        p.bar(ax, y + 1, length, 20, col)
        shown = "%.3f" % val if val < 10 else "%.2f" % val
        extra = " (204.5x denser)" if col == MOSS else ""
        p.text(ax + length + 8, y + 15, "%s%s%s" % (shown, TIMES, extra),
               11.4, col, weight=700)

    # Analytical summary callout inside left panel
    p.rect(x1 + 14, 424, x2 - x1 - 28, 70, FIELD, SAND_DEEP, 0.7, rx=2)
    p.text((x1 + x2) / 2, 444,
           "Why n1 is forbidden: pigeonhole nesting grows as (16/7)^d",
           11.4, RUST, "middle", weight=700)
    p.text((x1 + x2) / 2, 463,
           "n2 sparse overlays + <=128 B n5 xor WAL keep 256+ live branches",
           10.9, INK_2, "middle")
    p.text((x1 + x2) / 2, 480,
           "at 1.252x total memory inside L1/L2 cache with bit-exact rewind.",
           10.9, INK_2, "middle")

    # Right Panel: Five Verified Cross-Domain Companion Production Systems
    x1, x2 = HALF_R
    p.panel(x1, x2, "Verified companion domains (zero-shared-code checks)")
    for i, (dom, desc) in enumerate(COMPANION_BADGES):
        y = 160 + i * 66
        p.rect(x1 + 14, y, x2 - x1 - 28, 56,
               FIELD if i % 2 == 0 else PANEL, SAND_DEEP, 0.65, rx=2)
        p.rect(x1 + 14, y, 5.0, 56, MOSS if i % 2 == 0 else BLUE)
        p.text(x1 + 28, y + 21, dom, 12.2, INK, weight=700)
        p.text(x1 + 28, y + 41, desc, 10.4, INK_2)
    return p


# --------------------------------------------------------------- PLATE VI
ipr_V2_COLLAPSE = [
    ("asymmetric ipr v2 (vs 2-way)", 524288.0, "524,288", "b_f=16, b_b=4", BLUE, False),
    ("ipr-proof BitVec64 (vs fwd)", 9856.01, "9,856", "32/32 lean proofs", SAGE, False),
    ("shadow-inv v2 (64b pipeline)", 1.0995e11, "1.10e11", "160 sym nodes", OCHRE, True),
    ("Multi-Pole Scaffold (K=3)", 1.07e14, "1.07e14", "U58 Ribbon mitm", BLUE, True),
    ("shadow-inv v3 (GF(2)+revact)", 3.64e15, "3.64e15", "281Tx + 12.92x", MOSS, True),
]
Z3_SPEEDUPS = [
    ("HD_09 Turn-Off LSB1", 559875.35, "559,875", "14 ns vs 7.62 ms", MOSS, True),
    ("HD_11 Branchless Abs", 187221.25, "187,221", "20 ns vs 3.72 ms", MOSS, True),
    ("HD_02 SplitMix Mul", 130369.40, "130,369", "23 ns vs 3.04 ms", SAGE, True),
    ("HD_05 llvm lea 3*x", 3283.41, "3,283", "3.25 us vs 10.7 ms", BLUE, False),
    ("HD_06 MBA Add Mask", 3098.27, "3,098", "3.31 us vs 10.2 ms", BLUE, False),
    ("HD_12 UNSAT GoE", 1277.49, "1,277", "1.26 us vs 1.61 ms", OCHRE, False),
]


def plate_ipr_v2_shadow():
    p = Plate(
        "III", "hyperfactor-ipr  %s  next-gen ipr and shadow-inverse" % DOT,
        "ipr v2, rg-ipr Multi-Scale Collapse & shadow-inverse vs Z3",
        "Asymmetric, multi-pole, renormalization-group, and non-invertible shadow-inverse ipr "
        "collapse deep horizons and beat z3 4.8.12 by 791.74x.",
        "Left: log10 search collapse factors across ipr v2, ipr-proof, and shadow-inverse v2/v3. "
        "Right: native C-API speedup of shadow-inverse v3 against microsoft z3 4.8.12 on qf_bv.")

    # Left Panel: ipr v2 / rg-ipr / shadow-inverse collapse factors (log10, 0..16)
    x1, x2 = HALF_L
    p.panel(x1, x2, "Search collapse factors (log10)")
    ax, aw, top, bottom = x1 + 16, 396, 158, 412
    for power in (0, 4, 8, 12, 16):
        x = ax + power * aw / 16.0
        p.line(x, top, x, bottom, GRID, 0.7)
        p.text(x, bottom + 17, "10^{%d}" % power, 11.4, MUTED, "middle")
    scale_l = lambda v: math.log10(v) * aw / 16.0
    for i, (name, val, shown, detail, color, inside) in enumerate(ipr_V2_COLLAPSE):
        y = 162 + i * 49.5
        if i % 2 == 1:
            p.rect(ax, y - 2, aw, 43, FIELD, "none", opacity=0.55)
        length = scale_l(val)
        p.text(ax + 3, y + 11, name, 12.1, INK, weight=700 if color == MOSS else 400)
        p.text(ax + aw, y + 11, detail, 11.2, MUTED, "end")
        p.bar(ax, y + 17, length, 18.5, color)
        p.bar_value(ax, y + 17, length, 18.5, shown + TIMES, inside=inside)
    p.line(ax, top, ax, bottom, INK_2, 1.05)

    p.rect(ax, 444, aw, 48, FIELD, MOSS, 1.0, rx=2)
    mid_l = (x1 + x2) / 2
    p.text(mid_l, 463, "rg-ipr 3-scale pyramid: L = 16,384 steps in 0.278 ms (rtx 3070)",
           11.3, MOSS, "middle", weight=700)
    p.text(mid_l, 481, "0 drift  |  128/128 bad macros quarantined  |  19.23x causal splice",
           10.9, INK_2, "middle")

    # Right Panel: shadow-inverse v3 vs z3 4.8.12 (log10, 2..6)
    x1, x2 = HALF_R
    p.panel(x1, x2, "shadow-inverse v3 vs z3 4.8.12")
    p.text(x2 - 15, BODY_TOP + 22, "qf_bv speedup, log10", 11.4, MUTED, "end",
           style="italic")
    ax, aw, top, bottom = x1 + 16, 396, 158, 412
    scale_r = log_axis(p, ax, aw, top, bottom, 2, 6)
    for i, (name, val, shown, detail, color, inside) in enumerate(Z3_SPEEDUPS):
        y = 161 + i * 41.5
        if i % 2 == 1:
            p.rect(ax, y - 2, aw, 36, FIELD, "none", opacity=0.55)
        length = scale_r(val)
        p.text(ax + 3, y + 10.5, name, 11.8, INK, weight=700 if color == MOSS else 400)
        p.text(ax + aw, y + 10.5, detail, 11.0, MUTED, "end")
        p.bar(ax, y + 15.5, length, 16.5, color)
        p.bar_value(ax, y + 15.5, length, 16.5, shown + TIMES, inside=inside)
    p.line(ax, top, ax, bottom, INK_2, 1.05)

    p.rect(ax, 444, aw, 48, FIELD, MOSS, 1.0, rx=2)
    mid_r = (x1 + x2) / 2
    p.text(mid_r, 463, "Overall (12 suites, 192 solves): 791.74x faster than z3 4.8.12",
           11.5, MOSS, "middle", weight=700)
    p.text(mid_r, 481, "0.0792 ms vs 62.68 ms  |  192/192 exact agreement (0 errors)",
           10.9, INK_2, "middle")
    return p


# -------------------------------------------------------------- PLATE VII
MATH_MILESTONES = [
    ("Andrews-Curtis (All-n lean 4.37.1)",
     "28/28 Table 1 families + D(4) + P6(3)~P6(3)^{%s}; 166,466 MS" % SIGMA, MOSS),
    ("Kanamori-McAloon & Zero-Seed FMM",
     "g(4,5) >= 179 (+5); <3,4,5>_Z=48, <4,4,4>_Z=49 (123.8B flips)", BLUE),
    ("Quantum qldpc & Clifford+T Gates",
     "[[144,12,<=12]] Gross code in 51.2 ms; 48/48 lean gates", MOSS),
    ("Conway 99-Graph & Atlas Closures",
     "21 lean conway-99 theorems; 8 new Atlas closures (21/35)", BLUE),
    ("softforge-opt v1-v4 Compiler & ptx",
     "-65.9% llvm-19 cycles; 11.04x fips 203/204; 3.79 T/s ptx", OCHRE),
]
SBC_NODES = [
    ("ryzen 5 5600x (6T avx2)", 4.05, "4.05 s", "12.9 MiB RSS", MOSS, False),
    ("core i7-8559u (x86_64)", 8.72, "8.72 s", "11.8 MiB RSS", SAGE, False),
    ("rk3588 arm64 (4x A76)", 9.15, "9.15 s", "12.4 MiB RSS", BLUE, False),
    ("$35 arm64 sbc (Node A, 4x A53)", 37.08, "37.08 s", "11.6 MiB RSS", OCHRE, True),
    ("$35 arm64 sbc (Nodes B/C)", 40.49, "40.49 s", "10.5-12.8 MiB", OCHRE, True),
]


def plate_alpha_omega_sbc():
    p = Plate(
        "VII", "hyperfactor-ipr  %s  math frontier and $35 sbc proofs" % DOT,
        "alpha-omega mathematical frontier & $35 arm64 sbc speed proofs",
        "115 companion lean 4.37.1 math theorems paired with live from-scratch 7-target "
        "discovery runs in under 41 s on $35 arm64 boards.",
        "Left: five mathematical and superoptimization frontier milestones. Right: measured "
        "wall-clock seconds for the 7-target discovery suite across x86_64 and arm64 nodes.")

    # Left Panel: 5 Mathematical Milestone Cards
    x1, x2 = HALF_L
    p.panel(x1, x2, "Headline mathematical & compiler milestones")
    for i, (title, desc, stripe) in enumerate(MATH_MILESTONES):
        y = 154 + i * 67
        p.rect(x1 + 14, y, x2 - x1 - 28, 57,
               FIELD if i % 2 == 0 else PANEL, SAND_DEEP, 0.65, rx=2)
        p.rect(x1 + 14, y, 5.0, 57, stripe)
        p.text(x1 + 28, y + 22, title, 12.1, INK, weight=700)
        p.text(x1 + 28, y + 42, desc, 10.6, INK_2)

    # Right Panel: Bare-Silicon 7-Target Discovery Wall Time
    x1, x2 = HALF_R
    p.panel(x1, x2, "7-target discovery suite wall time")
    p.text(x2 - 15, BODY_TOP + 22, "seconds, lower is better", 11.4, MUTED, "end",
           style="italic")
    ax, aw, top, bottom = x1 + 16, 396, 158, 412
    for tick in (0, 10, 20, 30, 40):
        x = ax + tick * aw / 45.0
        p.line(x, top, x, bottom, GRID, 0.7)
        p.text(x, bottom + 17, "%ds" % tick, 11.4, MUTED, "middle")
    for i, (name, secs, shown, rss, color, inside) in enumerate(SBC_NODES):
        y = 163 + i * 49.5
        if i % 2 == 1:
            p.rect(ax, y - 2, aw, 43, FIELD, "none", opacity=0.55)
        length = secs * aw / 45.0
        p.text(ax + 3, y + 11, name, 12.1, INK, weight=700 if "$35" in name or i == 0 else 400)
        p.text(ax + aw, y + 11, rss, 11.2, MUTED, "end")
        p.bar(ax, y + 17, length, 18.5, color)
        p.bar_value(ax, y + 17, length, 18.5, shown, inside=inside)
    p.line(ax, top, ax, bottom, INK_2, 1.05)

    p.rect(ax, 444, aw, 48, FIELD, MOSS, 1.0, rx=2)
    mid_r = (x1 + x2) / 2
    p.text(mid_r, 463, "All 7 targets solved from zero seeds on $35 arm64 sbcs in < 41 s",
           11.4, MOSS, "middle", weight=700)
    p.text(mid_r, 481, "7-way bit-exact parity across x86_64, arm64 & rtx 3070 (0 fma)",
           10.9, INK_2, "middle")
    return p


# ------------------------------------------------------------- PLATE VIII
DATALOADER_ROWS = [
    ("M = 10^{6}", "6.45 ms (1.1 MiB)", "numpy: 18.6 ms (2.87x)", MOSS),
    ("M = 10^{8}", "5.79 ms (1.1 MiB)", "torch: 2,197 ms (379x)", MOSS),
    ("M = 10^{12}", "6.42 ms (1.1 MiB)", "torch/np: limit_err / oom", RUST),
    ("M = 10^{15}", "6.80 ms (1.1 MiB)", "8 PB array (OOM)", RUST),
    ("1.2%s10^{30} pairs" % TIMES, "7.81B pairs/s vram", "Shuffle impossible", BLUE),
]
COPROC_ROWS = [
    ("F1  sheaf-ipr (15.4 KiB L1d CSR, 256 sh)",
     "41.84 ns n5 branch (23.9M/s) | 1.005x O(deg) scaling", MOSS),
    ("F2  n3a known-bits + rv32i abstract vm",
     "0.79 ns 2^{64} proof (1.26B/s) | -51.5% MCA | wrap-sound", BLUE),
    ("F3  eqsat-ipr (l1d congruence closure)",
     "1.055 us spec+rollback (948K/s) | 0 heap | memcmp==0", MOSS),
    ("F4  audit10k + l1 incremental seal",
     "1,000,000 audits in 45.91 ms ($0) | 343,205x 20 B seal", OCHRE),
    ("F5  codefactory (256 sh, 21,020 LOC)",
     "122.75 ms (0.74 ms edit) | 0 bugs | 50.49 Gevals/s gpu", BLUE),
]


def plate_coprocessor_dataloader():
    p = Plate(
        "VI", "hyperfactor-ipr  %s  dataloader and silicon co-processor" % DOT,
        "softwarp-dataloader scale wall & compositional verification co-processor",
        "Flat O(1) memory sampling across 10^{15} tokens and 1.2%s10^{30} pairs paired with "
        "sub-millisecond compositional verification and code synthesis." % TIMES,
        "Left: softwarp-dataloader latency and flat ram against pytorch/numpy O(M) limits. "
        "Right: five-layer compositional verification and silicon co-processor stack.")

    # Left Panel: softwarp-dataloader vs O(M) wall
    x1, x2 = HALF_L
    p.panel(x1, x2, "softwarp-dataloader vs pytorch / numpy")
    for i, (scale_lbl, sw_txt, base_txt, badge_col) in enumerate(DATALOADER_ROWS):
        y = 154 + i * 56
        p.rect(x1 + 14, y, x2 - x1 - 28, 48,
               FIELD if i % 2 == 0 else PANEL, SAND_DEEP, 0.65, rx=2)
        p.rect(x1 + 14, y, 5.0, 48, badge_col)
        p.text(x1 + 27, y + 20, scale_lbl, 11.6, INK, weight=700)
        p.text(x1 + 150, y + 20, "softwarp: " + sw_txt, 11.0, MOSS, weight=700)
        p.text(x1 + 27, y + 39, "Baseline:", 10.6, MUTED)
        p.text(x1 + 88, y + 39, base_txt, 10.8,
               RUST if badge_col == RUST else INK_2,
               weight=700 if badge_col == RUST else 400)

    p.rect(x1 + 14, 440, x2 - x1 - 28, 52, FIELD, BLUE, 1.0, rx=2)
    mid_l = (x1 + x2) / 2
    p.text(mid_l, 460, "zero-ram elastic resharding: 1 -> 4 -> 8 -> 16 gpus",
           11.5, BLUE, "middle", weight=700)
    p.text(mid_l, 479, "0 duplicates  |  0 drops  |  O(1) deterministic checkpoint jump",
           10.9, INK_2, "middle")

    # Right Panel: Compositional Verification Co-Processor Stack
    x1, x2 = HALF_R
    p.panel(x1, x2, "compositional verification & co-processor stack")
    for i, (title, desc, stripe) in enumerate(COPROC_ROWS):
        y = 154 + i * 56
        p.rect(x1 + 14, y, x2 - x1 - 28, 48,
               FIELD if i % 2 == 0 else PANEL, SAND_DEEP, 0.65, rx=2)
        p.rect(x1 + 14, y, 5.0, 48, stripe)
        p.text(x1 + 27, y + 20, title, 11.8, INK, weight=700)
        p.text(x1 + 27, y + 39, desc, 10.6, INK_2)

    p.rect(x1 + 14, 440, x2 - x1 - 28, 52, FIELD, MOSS, 1.0, rx=2)
    mid_r = (x1 + x2) / 2
    p.text(mid_r, 460, "10-way cross-arch parity: 0xafed657aecc5aa31",
           11.5, MOSS, "middle", weight=700)
    p.text(mid_r, 479, "24 lean 4.37.1 modules (339 decls)  |  0 sorry  |  0 axioms",
           10.9, INK_2, "middle")
    return p


PLATES = [
    ("plate_01_hierarchy.svg", plate_hierarchy),
    ("plate_02_ipr_ablation.svg", plate_ipr),
    ("plate_03_ipr_v2_shadow_z3.svg", plate_ipr_v2_shadow),
    ("plate_04_merlin_funnel_tunnel.svg", plate_merlin),
    ("plate_05_coevolve_silicon.svg", plate_silicon),
    ("plate_06_coprocessor_dataloader.svg", plate_coprocessor_dataloader),
    ("plate_07_alpha_omega_sbc.svg", plate_alpha_omega_sbc),
    ("plate_08_cross_domain_ecosystem.svg", plate_cross_domain),
]


def main(argv):
    if len(argv) > 2:
        print("usage: %s [output_directory]" % argv[0], file=sys.stderr)
        return 2
    directory = argv[1] if len(argv) == 2 else "."
    os.makedirs(directory, exist_ok=True)
    for name, build in PLATES:
        print(build().write(directory, name))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
