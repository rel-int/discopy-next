# /// script
# requires-python = ">=3.12"
# dependencies = [
#   "discopy @ git+https://github.com/rel-int/discopy-next.git@6416fc6e46569b6ad1d621666d7c72ae8f19f00f",
#   "cairosvg", "uharfbuzz>=0.57", "fonttools",
# ]
# ///
"""Run with uv run half_turn.py (requires system Cairo)."""
from math import ceil
from pathlib import Path
from urllib.request import urlopen
from xml.etree.ElementTree import Element, SubElement, tostring

import uharfbuzz as hb
from fontTools.pens.svgPathPen import SVGPathPen
from cairosvg import svg2png
from discopy.ribbon import Box, Cap, Cup, Twist, Ty
from discopy.monoidal import Equation


X, Y = Ty("X+"), Ty("X-")
h, k = Box("h+", X, Y), Box("h-", Y, X)
snake = Cap(X.r, X) @ Y.r >> X.r @ h @ Y.r >> X.r @ Cup(Y, Y.r)

# Local relations on the two positive turns, not equations of free boxes.
full_turn = {h >> k: Twist(X), k >> h: Twist(Y)}


def other_snake(turn):
    return (Y.r @ Cap(X, X.r) >> Y.r @ turn @ X.r >> Cup(Y.r, Y) @ X.r)


# Both bends give the mate of h. Reflection instead gives the mate of
# the negative turn from X to Y (the inverse of k in the local model).
same_hand = other_snake(h)
reflection = other_snake(k.dagger())
equation = Equation(snake, h.r, same_hand)
assert h.r == h.l and reflection.dom == h.r.dom and reflection.cod == h.r.cod

black, orange = '#191919', '#FF8C00'


def canvas(label, width=100):
    svg = Element('svg', xmlns='http://www.w3.org/2000/svg',
                  width=str(round(width * 5.12)), height='512',
                  viewBox=f'0 0 {width} 100', role='img', **{'aria-label': label})
    defs = SubElement(svg, 'defs')

    def gradient(name, stops):
        grad = SubElement(defs, 'linearGradient', id=name,
                          gradientUnits='userSpaceOnUse', x1='0', x2='0',
                          y1=str(-depth * (upper.y - mid)),
                          y2=str(depth * (mid - lower.y)))
        for offset, colour, opacity in stops:
            SubElement(grad, 'stop', offset=str(offset), **{
                'stop-color': colour, 'stop-opacity': str(opacity)})

    gradient('rim', [(0, black, 1), (.26, '#47423d', 1), (.49, '#ffc578', 1),
                     (.75, '#b55400', 1), (1, orange, 1)])
    gradient('shade', [(t, '#190c00', alpha) for t, alpha in
                       [(0, 0), (.47, .532), (.55, .7), (1, 0)]])
    return svg


def ribbon(svg, diagram, centre):
    """Reflect the bends independently of the handedness of the turn."""
    drawing = diagram.to_drawing()
    ports = {(n.kind, getattr(n, 'j', None), n.i): p
             for n, p in drawing.positions.items() if n.kind != 'box'}
    start, end = ports['dom', None, 0], ports['cod', None, 0]
    straight = start.x == end.x
    transform = f'translate({centre} 50)'
    if straight:
        # The dual turns the whole drawing through 180 degrees in the page.
        transform += ' rotate(180)'
    group = SubElement(svg, 'g', transform=transform)
    width = 8.5
    bends = group
    if not straight:
        axis = ports['box_dom', 1, 0].x
        pitch = 68 / abs(start.x - end.x)
        radius = pitch * abs(start.x - axis) / 2
        outer, inner = radius + width, radius - width
        if start.x < end.x:
            bends = SubElement(group, 'g', transform='scale(-1 1)')
    for colour, angle, boundary in [(black, 0, end), (orange, 180, start)]:
        tip = 80 * abs(boundary.y / drawing.height - .5)
        if straight:
            bend = f'V{-tip}H{width}V-14'
        else:
            x = -abs(boundary.x - axis) * pitch
            bend = (f'a{inner} {inner} 0 0 0 {-2*inner} 0V{tip}H{x-width}V-14'
                    f'a{outer} {outer} 0 0 1 {2*outer} 0')
        if colour == black:
            SubElement(bends, 'path', d=f'M{-width} -14{bend}',
                       fill='none', stroke='white',
                       **{'stroke-width': '4', 'stroke-linejoin': 'round'})
        SubElement(bends, 'path', fill=colour, transform=f'rotate({angle})',
                   d=f'M-3 0C-6 -3 {-width} -7 {-width} -14'
                     f'{bend}C{width} -7 6 -3 3 0Z')
    if diagram == reflection:
        group = bends
    SubElement(group, 'path', fill='url(#shade)',
               d=f'M{-width} -14H{width}C{width} -7 6 -3 3 0'
                 f'C6 3 {width} 7 {width} 14H{-width}'
                 f'C{-width} 7 -6 3 -3 0C-6 -3 {-width} -7 {-width} -14Z')
    # The far edge slips under the rim. The near edge follows it halfway.
    SubElement(group, 'path', fill='white',
               d='M10.5 -14C10.5 -7 7 -3 3 0C6 -3 8.5 -7 8.5 -14Z'
                 'M-10.5 -14C-10.5 -6 -7 -2 -3.9 .6'
                 'C-1.42 2.68 1.375 4.25 3.875 6.625'
                 'L-1 0C-4 -4 -8.5 -8 -8.5 -14Z')
    SubElement(group, 'path', fill='url(#rim)',
               d=f'M{-width} -14C{-width} -8 -6 -4 -3 0C0 4 {width} 9 {width} 14'
                 f'C{width} 7 6 4 3 0C0 -4 {-width} -9 {-width} -14Z')


def logo():
    svg = canvas('DisCoPy half-turn ribbon')
    ribbon(svg, snake, 50)
    return svg


def study(ink, mirror=False):
    label = 'Literal mirror study' if mirror else 'Half-turn snake equation'
    svg = canvas(label, 332)
    ribbon(svg, snake, 50)
    ribbon(svg, h.r, 166)
    ribbon(svg, reflection if mirror else same_hand, 282)
    for x in (126, 206):
        SubElement(svg, 'path', stroke=ink, d=f'M{x-11} 45h22m-22 10h22',
                   **{'stroke-width': '4'})
    return svg


google = 'https://raw.githubusercontent.com/google/fonts/main/ofl/'
fonts = {
    'manrope': (google + 'manrope/Manrope%5Bwght%5D.ttf', {'wght': 600}),
    'dm-sans': (google + 'dmsans/DMSans%5Bopsz,wght%5D.ttf',
                {'wght': 500, 'opsz': 36}),
    'lm-sans': ('https://mirrors.rit.edu/CTAN/fonts/lm/fonts/opentype/'
                'public/lm/lmsans10-regular.otf', {}),
}


def lettering(url, axes):
    """Shape with HarfBuzz and outline the glyphs at a shared cap height."""
    with urlopen(url, timeout=30) as response:
        font = hb.Font(hb.Face(response.read()))
    font.set_variations(axes)
    scale = 48 / font.get_glyph_extents(font.get_nominal_glyph(ord('H'))).y_bearing
    buffer = hb.Buffer()
    buffer.add_str('DisCoPy')
    buffer.guess_segment_properties()
    hb.shape(font, buffer)
    paths = []
    x = 0
    for glyph, pos in zip(buffer.glyph_infos, buffer.glyph_positions):
        pen = SVGPathPen(None)
        font.draw_glyph_with_pen(glyph.codepoint, pen)
        paths.append((x + pos.x_offset, pos.y_offset, pen.getCommands()))
        x += pos.x_advance
    return scale, paths, ceil(120 + scale * x)


def wordmark(ink, scale, paths, width):
    svg = canvas('DisCoPy', width)
    ribbon(svg, snake, 50)
    group = SubElement(svg, 'g', fill=ink,
                       transform=f'translate(108 71) scale({scale} {-scale})')
    for x, y, path in paths:
        SubElement(group, 'path', d=path, transform=f'translate({x} {y})')
    return svg


def save(name, svg):
    image = tostring(svg, encoding='utf-8')
    Path(name + '.svg').write_bytes(image)
    svg2png(bytestring=image, write_to=name + '.png')


if __name__ == '__main__':
    save('half_turn', logo())
    variants = [('on-white', black), ('on-black', 'white')]
    for suffix, ink in variants:
        save('snake-' + suffix, study(ink))
        save('mirror-' + suffix, study(ink, mirror=True))
    for name, source in fonts.items():
        outlines = lettering(*source)
        for suffix, ink in variants:
            save(name + '-' + suffix, wordmark(ink, *outlines))
