Monoidal functors take an optional `location_map`, from locations to pairwise
disjoint sets of locations, possibly empty: the image of a box may use only the
union of the images of its locations, a box without locations stays central,
and so boxes with disjoint locations keep disjoint images, a sufficient
condition for guarded zipping
([next#1249](https://github.com/rel-int/discopy-next/pull/1249)).
