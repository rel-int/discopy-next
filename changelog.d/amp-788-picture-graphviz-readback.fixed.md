`drawing.picture` reads back graphviz pictures of cups, caps, loops and traces, drawn
as explicit cup and cap nodes and circles, each wire of the type of its ports,
on the whole image, and `samples` scales a graphviz picture to fit instead of
dropping it, down to `MIN_SCALE`, 8 pixels per unit, under which K5 and K6 do
not read back ([next#1305](https://github.com/rel-int/discopy-next/pull/1305)).
