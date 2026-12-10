# -*- coding: utf-8 -*-

"""
The former name of :mod:`~discopy.dataflow.copydiscard`: every name of this
module is a deprecated alias of the one there, kept for one release.
"""

import discopy.dataflow.copydiscard as new
from discopy.utils import deprecated_alias

ALIASES = {
    name: f"discopy.dataflow.copydiscard.{name}"
    for name in dir(new) if not name.startswith("_")}

__getattr__ = deprecated_alias(__name__, ALIASES)
