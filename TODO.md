# TODO

> Part of the discopy.photonic reorganisation. Plan and context: https://ampcode.com/artifacts/photonic-reorganisation-decisions-9f6577b9-4efc-44d9-a2c8-ea95cf4b42f9 (review thread T-645c92d8-3550-4889-bf50-8c007fbf5dbf). Rulings: licence 1(a), imports only go photonic → discopy; scope 2(a), reorganise inside the package, with a later dimension-inference + tensor.Functor form as the target. Other threads are working in parallel on other files (one is on ZX converters in `core/zx.py`), so stay inside your files and keep edits to box methods in `core/zx.py` minimal.
> 
> Your task, decision 8(a), behaviour preserved: gather the truncation algorithm (`to_tensor`, `truncation`, `truncation_specification`, `determine_output_dimensions`, `photon_number_transform`, the light-cone walk in `utils/misc.py`) in one module; replace the `PhotonNumberPreservation` flag with overriding; make the wire kind a property of `Ob` instead of string tests (`ob.name == "bit"`) and `isinstance(ty, Bit)` (dead on spiders); drop `Mode(n)`/`Bit(n)` as classes. Files: `core/diagram.py` (to_tensor), `utils/misc.py`, box methods in `core/zw.py`, `core/control.py`. Keep tests passing. Do the work yourself, don't create other threads.

- [x] gather to_tensor, the light-cone walk and the default box truncation in `core/truncation.py`
- [x] replace `PhotonNumberPreservation` with overriding `photon_number_transform`
- [x] `Ob.is_mode` / `Ob.is_bit` instead of string tests and `isinstance(ty, Bit)`
- [x] `Mode(n)` / `Bit(n)` as functions rather than classes
- [x] changelog fragment
