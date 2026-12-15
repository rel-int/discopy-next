{{ name | escape | underline}}

.. autoclass:: {{ fullname }}
   :show-inheritance:

The traced term inherits its binding and evaluation from the class below.
Its examples use :mod:`~discopy.feedback`, where ``U.delay()`` can differ
from ``U``. In :mod:`~discopy.traced` the two types coincide.

.. currentmodule:: discopy.feedback

.. autoclass:: TraceTerm
   :members:
   :member-order: bysource
