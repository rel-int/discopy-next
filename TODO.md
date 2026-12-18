# TODO

> Fix rel-int/discopy-next#1220: a functor that is the identity on objects and boxes does not send a diagram with a layer of several boxes to itself: the functor tensors the images of a layer's boxes, which whiskers them one after another, so a foliated layer comes back unfoliated. Map a layer to the layer of the images when each image is one layer, add a regression test and a changelog fragment, run the checks, open a ready PR.

- [ ] map a layer to the one layer of its images when each is one layer
- [ ] regression test `I(d) == d`
- [ ] changelog fragment
- [ ] checks: tests of touched modules, copydiscard, lambek, closed, monoidal, doctests, pflake8, ruff, ty
