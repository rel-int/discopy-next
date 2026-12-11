"""
Utility functions which are used in the package.

.. admonition:: Functions
    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:
"""

import numpy as np


def hashable(value):
    """
    A value as a hashable one, a list or an array as the tuple of its own
    hashable entries, so that a semantic attribute can go in a
    :meth:`setoid` without making the box unhashable, as an
    unhashable :code:`data` makes a :class:`~discopy.cat.Box`.

    Example
    -------
    >>> assert hashable([[1, 2], [3]]) == ((1, 2), (3, ))
    >>> assert hashable(np.array([1, 2])) == (1, 2)
    >>> assert hashable(np.array(1)) == 1
    >>> assert hashable("xy") == "xy"

    An array of another backend is read through its :code:`tolist`, unless
    it has no concrete value, e.g. a JAX tracer.
    """
    if not isinstance(value, (list, tuple, np.ndarray))\
            and hasattr(value, "tolist"):
        try:
            return hashable(value.tolist())
        except TypeError:
            return value
    if isinstance(value, np.ndarray) and not value.ndim:
        return value.item()
    if isinstance(value, (list, tuple, np.ndarray)):
        return tuple(map(hashable, value))
    return value


def listed(internal_states: tuple) -> tuple[list, ...]:
    """
    The internal states as lists of numbers, which is how a box keeps them,
    so that its representation and its tree read them back: they are
    declared as lists and used as arrays, and `STYLE.md` reads a
    representation holding an array up to elision.

    >>> listed((np.array([1, 0]), [0, 1]))
    ([1, 0], [0, 1])
    """
    return tuple(np.asarray(state).tolist() for state in internal_states)


def _build_w_layer(n_nonzero_counts, dagger=False):
    # pylint: disable=import-outside-toplevel
    from discopy.photonic.core import zw
    layer = zw.Id(0)
    for count in n_nonzero_counts:
        if count > 1:
            w_gate = zw.W(count)
            layer @= w_gate.dagger() if dagger else w_gate
        elif count == 1:
            layer @= zw.Id(1)
        else:
            layer @= zw.Create(0) if dagger else zw.Select(0)
    return layer


def matrix_to_zw(U, dense=False):
    """
    The ZW diagram of a matrix: a W layer, an endomorphism per entry, a
    permutation and a dual W layer. A zero entry is left out unless
    :code:`dense`, which keeps every entry, e.g. one whose value is zero at
    a point but whose derivative is not.
    """
    # pylint: disable=import-outside-toplevel
    from discopy.photonic.core import zw

    nonzero = np.ones(U.shape, dtype=bool) if dense\
        else np.asarray(U != 0, dtype=bool)
    diagram = _build_w_layer(nonzero.sum(axis=1), dagger=False)

    # endomorphism layer
    endo_layer = zw.Id(0)
    rows, cols = np.nonzero(nonzero)
    for r, c in zip(rows, cols):
        endo_layer @= zw.Endo(U[r, c])

    diagram >>= endo_layer

    # permutation: the position of each nonzero entry, read row by row,
    # sent to its position read column by column
    sorted_indices = np.lexsort((rows, cols))
    flat = U.shape[1] * rows[sorted_indices] + cols[sorted_indices]
    nonzero_before = np.concatenate([[0], np.cumsum(nonzero.flatten())])
    permutation = [int(nonzero_before[i]) for i in flat]

    if permutation:
        diagram = diagram.permute(*permutation)

    # W-dagger layer
    diagram >>= _build_w_layer(nonzero.sum(axis=0), dagger=True)

    return diagram


def occupation_numbers(n_photons, m_modes):
    """
    Returns vectors of occupation numbers for n_photons in m_modes.

    Example
    -------
    >>> occupation_numbers(3, 2)
    [(3, 0), (2, 1), (1, 2), (0, 3)]
    >>> occupation_numbers(2, 3)
    [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
    """
    if not n_photons:
        return [m_modes * (0,)]
    if not m_modes:
        raise ValueError(f"Can't put {n_photons} photons in zero modes!")
    if m_modes == 1:
        return [(n_photons,)]
    return [
        (head,) + tail
        for head in range(n_photons, -1, -1)
        for tail in occupation_numbers(n_photons - head, m_modes - 1)
    ]


def multinomial(lst: list) -> int:
    """Returns the multinomial coefficient for a given list of numbers"""
    # https://stackoverflow.com/questions/46374185/does-python-have-a-function-which-computes-multinomial-coefficients
    res, i = 1, int(sum(lst))
    i0 = lst.index(max(lst))
    for a in lst[:i0] + lst[i0 + 1:]:
        for j in range(1, a + 1):
            res *= i
            res //= j
            i -= 1
    return res


def compare_arrays_of_different_sizes(
    array_1: list | np.ndarray, array_2: list | np.ndarray, tol: float = 1e-08
) -> bool:
    """ZW diagrams which are equal in infinite dimensions
    might be intrepreted as arrays of different dimensions
    if we truncate them to a finite number of dimensions.

    The comparison is :code:`np.allclose`'s with an absolute tolerance only,
    so a NaN is unequal to everything, itself included, while two matching
    infinities are equal.

    >>> inf, nan = float("inf"), float("nan")
    >>> compare_arrays_of_different_sizes([1, 2], [1, 2, 3])
    True
    >>> compare_arrays_of_different_sizes([1, nan], [1, 2])
    False
    >>> compare_arrays_of_different_sizes([1, nan], [1, nan])
    False
    >>> compare_arrays_of_different_sizes([inf], [inf])
    True
    >>> compare_arrays_of_different_sizes([inf], [-inf])
    False
    """

    # See https://stackoverflow.com/questions/46042469/compare-two-arrays-with-different-size-python-numpy  # noqa: E501
    a, b = np.array(array_1).flatten(), np.array(array_2).flatten()
    n = min(len(a), len(b))
    return bool(np.allclose(a[:n], b[:n], rtol=0, atol=tol, equal_nan=False))


def basis_vector_from_kets(
    indices: list | np.ndarray, max_index_sizes: list | np.ndarray
):
    """Each index from indices specifies the index
    of a "1" in a state basis vector (the occupation number)
    - max_index_sizes specifies the maximum index size (not the maximum index)
    """

    if any(not 0 <= i < j for i, j in zip(indices, max_index_sizes)):
        raise ValueError(
            "Each index must be non-negative and smaller than "
            "the corresponding max index size"
        )

    j = 0
    for k, i_k in enumerate(indices):
        j += i_k * (np.prod(np.array(max_index_sizes[k + 1:]), dtype=int))
    return j


def amplitudes_2_tensor(perceval_result, input_occ, output_occ):
    # pylint: disable=import-outside-toplevel
    from discopy.tensor import Tensor
    from discopy.frobenius import Dim

    dom_dims = [
        int(max(np.array(input_occ)[:, i]) + 1)
        for i in range(len(input_occ[0]))
    ]
    cod_dims = [
        int(max(np.array(output_occ)[:, i]) + 1)
        for i in range(len(output_occ[0]))
    ]

    tensor_result_array = np.zeros(
        (int(np.prod(dom_dims)), int(np.prod(cod_dims))), dtype=complex
    )

    for i, o in enumerate(input_occ):
        for j, o_out in enumerate(output_occ):
            i_basis = basis_vector_from_kets(o, dom_dims)
            j_basis = basis_vector_from_kets(o_out, cod_dims)
            tensor_result_array[i_basis, j_basis] = perceval_result[i, j]
    return Tensor(tensor_result_array, Dim(*dom_dims), Dim(*cod_dims))


def tensor_2_amplitudes(
    tn_diagram,
    n_photons_out,
) -> np.ndarray:
    """Convert the prob output of the tensor
    network to the perceval prob output"""
    # pylint: disable=import-outside-toplevel
    import warnings

    output = tn_diagram.eval().array.flatten()
    idxs = list(occupation_numbers(n_photons_out, len(tn_diagram.cod)))
    cod = list(tn_diagram.cod.inside)

    if sum(cod) < n_photons_out:
        warnings.warn(
            "It is likely that the Tensor diagram has been "
            "truncated with dimensions which are "
            "too low for the n_photons_out. "
            "The results might be incorrect."
        )

    res = []
    for i in idxs:
        try:
            basis = basis_vector_from_kets(i, cod)
            res.append(output[basis])
        except ValueError:
            res.append(0.0)
            warnings.warn(
                f"The basis vector {i} is out of bounds of "
                f"the codomain {cod}. Setting to 0."
            )

    return np.array(res)


def explode_channel(
    kraus,
    channel_class=None,
    circuit_class=None,
):
    # pylint: disable=import-outside-toplevel
    from discopy.photonic.channel import Channel, Ty, Diagram

    if channel_class is None:
        channel_class = Channel
    if circuit_class is None:
        circuit_class = Diagram

    arrows = []
    for layer in kraus.to_staircases():
        (generator, offset), = layer.inside[0].boxes_and_offsets
        left = layer.dom[:offset]
        right = layer.dom[offset + len(generator.dom):]
        channel = channel_class(
            generator.name,
            generator,
        )

        arrows.append(
            Ty.from_optyx(left) @
            channel @
            Ty.from_optyx(right)
        )

    if len(arrows) == 0:
        return channel_class("Id", kraus)

    return channel_class.then(*arrows)


def calculate_num_creations_selections(dgrm) -> tuple:
    """Calculate the number of creations and selections in the diagram"""
    # pylint: disable=import-outside-toplevel
    from discopy.photonic.core import diagram, zw

    n_selections = 0
    n_creations = 0

    if not isinstance(dgrm, diagram.Sum):
        for box, _ in zip(dgrm.boxes, dgrm.offsets):
            if isinstance(box, zw.Create):
                n_creations += sum(box.photons)
            elif isinstance(box, zw.Select):
                n_selections += sum(box.photons)
    else:
        arr_selections_creations = []
        for term in dgrm.terms:
            arr_selections_creations.append(
                calculate_num_creations_selections(term)
            )
        n_selections = max(i[0] for i in arr_selections_creations)
        n_creations = max(i[1] for i in arr_selections_creations)
    return n_selections, n_creations


def filter_occupation_numbers(
    allowed_occupation_configurations: list[list[int]],
    input_dims: list[int],
) -> list[list[int]]:
    """Filter the occupation numbers based on the input dimensions"""
    return [
        config
        for config in allowed_occupation_configurations
        if all(
            list(config[i] <= input_dims[i] for i in range(len(input_dims)))
        )
    ]


def invert_perm(p):
    q = [0] * len(p)
    for out, inn in enumerate(p):
        q[inn] = out
    return q
