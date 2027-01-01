> let's drop the work on optimiser for now and focus on the refactor to the existing code, I don't think we need a global optimisation, the scan which only reshapes as much as needed deterministically is enough

- [ ] Restore what the removed recentering did: braided tilt (test/braided.py), closed Eval and Curry alignment, nicer layout, spider legs, continuous spider steps (test/hypergraph.py)
- [ ] Update the tests that expect a laxator or a broken dagger contravariance (rewrite.Rewrite.frames, moves, test_Drawing_dagger_laws) now that both hold
- [ ] Regenerate the image and tikz baselines (about 84 images and 7 tikz files) and review them
- [ ] toumix rules how this relates to #1355 (close it, since the scan is associative without factors)
- [ ] toumix rules what the discopy-lean proof of #711 does: remodel then as the scan, or stay about the old layout
- [ ] toumix confirms the public names is_rigid, is_centred, constraints, scan, centre_boxes
