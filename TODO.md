> Draw one architecture diagram of our whole pipeline as a double diagram, filling a 16:9 slide. Alexis (toumix) asked for this. In his words, after asking for a deck of just two graph pictures with no text:
>
> > then make one architecture diagram for the whole pipeline, use the double diagram drawing to lay the pipeline out of the whole rectangle of the slide with horizontal and vertical wires
>
> Best is a real `discopy.double` diagram, checked to compose, drawn by DisCoPy. If the drawing needs new code, write the smallest version that draws this diagram, on a branch stacked on #1296, and don't change existing baselines.
>
> Then, from Alexis:
>
> > no keep the span draw it with the new pasting module and node with three arrows pointing out
> > in fact there should be another arrow from peirce to lean with a proper commutative diagram of lexicons

- [WIP] @T-2b82f70f-2026-12-22 20:48 `discopy.drawing.double`, squares with wires on four sides, given where the boxes go
- [ ] the pipeline as one double diagram, checked to compose
- [ ] @toumix corrects the layout and the reading of the wires
- [ ] @toumix confirms the public names `Diagram.draw`, `discopy.drawing.double`, `strands`, `segments`
- [ ] merge `main` once `amp/double` has it, and run the gates again
