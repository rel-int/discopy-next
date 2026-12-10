> cubic-dev-ai review on PR #1027 (discopy/drawing/backend.py:3117):
> P2: Transparent spider labels on dark coloured regions become unreadable. Pass `self.foreground("black", node.box.dom, node.box.cod)` as the label color while retaining adaptive mode only for neutral regions.

- [x] discopy/drawing/backend.py:3117 Use foreground colour for transparent spider labels on dark coloured regions
