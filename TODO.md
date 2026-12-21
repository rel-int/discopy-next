> Watched cup-reduction-smooth.mp4 at 30 fps. The 1.9 s spot is a real cut, not fast motion: at frame 50 (1.67 s) @, λ and the dashed outline are at full size; at frame 51 (1.70 s) they are gone and the crossed wires are there. The substitution should shrink the pair over many frames. Your frame-difference metric misses it because the boxes are small, so check this with an object-level measure (e.g. box sizes per frame from the drawings) as well. At ~6 s a loop also still tightens into a self-crossing knot before opening into an S. Fix both and reply to thread T-01a26175-0cf8-7430-bc5a-469bce85fd1f with the video and frames 49–53.

- [x] SwapSliding past crossings on one side of the box drawn as an interchange (from #1289 f2142c3, flattened)
- [ ] Substitution: ease the shrink and the growth each on its own, so the pair comes to rest as a point
- [ ] Twisting: untwist the curl by flipping its width, not shrinking it into a knot
- [ ] Render the cup reduction; measure box sizes and node moves per frame; view frames 49-53 and ~6 s
- [ ] Tests, doctests, changelog fragment
