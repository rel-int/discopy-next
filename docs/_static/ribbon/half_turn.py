# /// script
# requires-python = ">=3.12"
# dependencies = [
#   "discopy @ git+https://github.com/rel-int/discopy-next.git@6416fc6e46569b6ad1d621666d7c72ae8f19f00f",
#   "cairosvg",
# ]
# ///
"""Run with uv run half_turn.py (requires system Cairo)."""
from pathlib import Path
from xml.etree.ElementTree import Element, SubElement, tostring

from cairosvg import svg2png
from discopy.ribbon import Box, Cap, Cup, Twist, Ty


X, Y = Ty("X+"), Ty("X-")
h, k = Box("h+", X, Y), Box("h-", Y, X)
snake = Cap(X.r, X) @ Y.r >> X.r @ h @ Y.r >> X.r @ Cup(Y, Y.r)

# Local relations on the two positive turns, not equations of free boxes.
full_turn = {h >> k: Twist(X), k >> h: Twist(Y)}


def logo():
    """Fit the snake's ports to the artboard and paint one ribbon face per bend."""
    drawing = snake.to_drawing()
    ports = {(n.kind, getattr(n, 'j', None), n.i): p
             for n, p in drawing.positions.items() if n.kind != 'box'}
    start, end = ports['dom', None, 0], ports['cod', None, 0]
    upper, lower = ports['box_cod', 0, 1], ports['box_dom', 2, 0]
    centre = ports['box_dom', 1, 0].x
    pitch = 68 / (start.x - end.x)
    radius = pitch / 2
    width = radius / 2
    depth = 28 / (upper.y - lower.y)
    mid = (upper.y + lower.y) / 2
    white, orange = '#FFFFFF', '#FF8C00'
    svg = Element('svg', xmlns='http://www.w3.org/2000/svg', width='512',
                  height='512', viewBox='0 0 100 100', role='img',
                  **{'aria-label': 'DisCoPy half-turn ribbon'})
    defs = SubElement(svg, 'defs')

    def gradient(name, stops):
        grad = SubElement(defs, 'linearGradient', id=name,
                          gradientUnits='userSpaceOnUse', x1='0', x2='0',
                          y1=str(-depth * (upper.y - mid)),
                          y2=str(depth * (mid - lower.y)))
        for offset, colour, opacity in stops:
            SubElement(grad, 'stop', offset=str(offset), **{
                'stop-color': colour, 'stop-opacity': str(opacity)})

    gradient('rim', [(0, white, 1), (.26, '#fff3e3', 1), (.49, '#ffc578', 1),
                     (.75, '#b55400', 1), (1, orange, 1)])
    gradient('shade', [(t, '#190c00', alpha) for t, alpha in
                       [(0, 0), (.18, .05), (.47, .42), (.55, .7), (1, 0)]])
    group = SubElement(svg, 'g', transform='translate(50 50)')
    outer, inner = radius + width, radius - width
    # The lower face is the upper face rotated about the edge-on section.
    for colour, angle, boundary, bend in [(white, 0, end, upper),
                                          (orange, 180, start, lower)]:
        x = -abs(boundary.x - centre) * pitch
        y = -abs(bend.y - mid) * depth
        tip = 40 * abs(boundary.y - mid) / (drawing.height / 2)
        bend_path = (f'a{inner} {inner} 0 0 0 {-2*inner} 0V{tip}H{x-width}V{y}'
                     f'a{outer} {outer} 0 0 1 {2*outer} 0')
        contour = (f'M-3 0C-6 -3 {-width} -7 {-width} {y}'
                   f'{bend_path}C{width} -7 6 -3 3 0Z')
        turn = f'rotate({angle})'
        if colour == white:
            SubElement(group, 'path', d=f'M{-width} {y}{bend_path}',
                       fill='none', stroke='black',
                       **{'stroke-width': '4', 'stroke-linejoin': 'round'})
        SubElement(group, 'path', fill=colour, transform=turn, d=contour)
    SubElement(group, 'path', fill='url(#shade)',
               d=f'M{-width} -14H{width}C{width} -7 6 -3 3 0'
                 f'C6 3 {width} 7 {width} 14H{-width}'
                 f'C{-width} 7 -6 3 -3 0C-6 -3 {-width} -7 {-width} -14Z')
    # The far edge slips under the rim. The near edge follows it halfway.
    SubElement(group, 'path', fill='black',
               d='M10.5 -14C10.5 -7 7 -3 3 0C6 -3 8.5 -7 8.5 -14Z'
                 'M-10.5 -14C-10.5 -6 -7 -2 -3.9 .6'
                 'C-1.42 2.68 1.375 4.25 3.875 6.625'
                 'L-1 0C-4 -4 -8.5 -8 -8.5 -14Z')
    SubElement(group, 'path', fill='url(#rim)',
               d=f'M{-width} -14C{-width} -8 -6 -4 -3 0C0 4 {width} 9 {width} 14'
                 f'C{width} 7 6 4 3 0C0 -4 {-width} -9 {-width} -14Z')
    return tostring(svg, encoding='utf-8')


if __name__ == '__main__':
    image = logo()
    Path('half_turn.svg').write_bytes(image)
    svg2png(bytestring=image, write_to='half_turn.png')
