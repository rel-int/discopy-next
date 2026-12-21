> let’s call it location_map and make it an optional attribute of functors, required only for acting on boxes with non-empty locations if it’s given as a dict we can check the condition at build time otherwise as a lambda we check only when called on a box … each location can go to a set of locations

- [x] Preserve disjoint unions of locations and bound box images by the union, with tests and docs.
