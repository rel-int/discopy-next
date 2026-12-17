"""Run with monads.py beside this file, DisCoPy with manim, DejaVu and ffmpeg."""
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory

from manim import tempconfig
from PIL import Image, ImageDraw, ImageFont

source = Path(__file__).with_name('monads.py')
proof = run_path(str(source))['proof']
lines = source.read_text().splitlines()
start = next(i for i, line in enumerate(lines) if line.startswith('M, p ='))
code = lines[start:lines.index('proof = r') + 2]
calls = [i for i, line in enumerate(code) if line.startswith('r = r.then_at(')]
assert len(calls) == len(proof.inside) == len(proof.moves())
fps, seconds = 30, 1.6


def panel(index):
    image = Image.new('RGB', (1280, 1080), '#fcfcfc')
    draw = ImageDraw.Draw(image)
    ink, green = '#172538', '#00675e'
    title = ImageFont.truetype('DejaVuSans-Bold.ttf', 43)
    key = ImageFont.truetype('DejaVuSans.ttf', 26)
    mono = ImageFont.truetype('DejaVuSansMono.ttf', 35)
    note = ImageFont.truetype('DejaVuSans.ttf', 28)
    done = index == len(calls)
    row = len(code) - 1 if done else calls[index]
    if done:
        caption = 'ST is associative'
    else:
        step, = proof.inside[index].steps
        caption = step.name
        if hasattr(step, 'top'):
            caption = f'Interchange {step.top} and {step.bottom}'
        elif step.is_dagger:
            caption += ' in reverse'
    draw.line((0, 48, 0, 1032), '#cad7dc', 2)
    draw.text((54, 34), f'{min(index + 1, len(calls)):02} / {len(calls)}',
              green, title)
    draw.text((274, 34), caption, ink, title)
    draw.text((54, 103), 'DisCoPy  /  ST associativity  ·  '
              's = μS   t = μT   L = λ : TS → ST   ·   '
              'A, B associate  D, E slide', ink, key)
    for i, line in enumerate(code):
        y = 157 + 44 * i
        if i == row:
            draw.rectangle((34, y, 1246, y + 46), '#c7f3e8')
            draw.rectangle((34, y, 41, y + 46), green)
        draw.text((54, y), line, green if i == row else ink, mono)
    draw.line((54, 978, 1230, 978), '#cad7dc', 2)
    draw.text((54, 996), 'then_at(step, layer, offset)   ·   Count layers '
              'down and wires across, starting at 0.', ink, note)
    return image


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        native = Path(directory) / 'native.mp4'
        with tempconfig(dict(pixel_width=640, pixel_height=1080,
                             frame_width=8 * 640 / 1080, frame_height=8,
                             frame_rate=fps, verbosity='WARNING')):
            proof.to_manim(path=str(native), run_time=seconds, easing='move',
                           smooth_wires=False, wire_labels=False,
                           linewidth=2, nodesize=2)
        for i in range(len(calls) + 1):
            panel(i).save(Path(directory) / f'{i}.png')
        run(['ffmpeg', '-loglevel', 'error', '-y', '-i', str(native),
             '-framerate', f'{fps}/{round(seconds * fps)}', '-i',
             f'{directory}/%d.png', '-filter_complex',
             f'[1:v]fps={fps},format=yuv420p[code];'
             '[0:v][code]hstack=shortest=1', '-c:v', 'libx264', '-crf', '0',
             '-movflags', '+faststart', 'ST.mp4'], check=True)
        run(['ffmpeg', '-loglevel', 'error', '-y', '-i', 'ST.mp4',
             '-filter_complex', 'fps=15,scale=1152:-1:flags=lanczos,split[a][b];'
             '[a]palettegen[p];[b][p]paletteuse=dither=none', 'ST.gif'],
            check=True)
