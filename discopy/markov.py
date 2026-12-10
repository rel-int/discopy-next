# -*- coding: utf-8 -*-

"""
The former name of :mod:`~discopy.copydiscard`: every name of this module is a
deprecated alias of the one there, kept for one release.
"""

import discopy.copydiscard as new
from discopy.utils import deprecated_alias

ALIASES = {
    name: f"discopy.copydiscard.{name}"
    for name in dir(new) if not name.startswith("_")}

ALIASES["Merge"] = "discopy.comarkov.Merge"

__getattr__ = deprecated_alias(__name__, ALIASES)
