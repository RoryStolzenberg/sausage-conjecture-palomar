"""Writing generated Lean files as modules of the Lean module system.

A generator composes a file as plain Lean source that starts with its `import` lines. `as_module`
turns that header into a module header: `module`, then every `import X` as `public import X`,
then `@[expose] public section`, so that the certificate data and theorems are visible, with
their values, to importing modules. Nothing after the imports is changed.

Build chains. Lake compiles every module whose imports are built, all at once, and the large
certificate modules need several GB of memory each. `regenerate.py` therefore arranges the
dimension-specific certificate modules in a few chains (`CHAIN`: module -> the module before it in
its chain), and `write_module` adds to each module an import of its predecessor, so that at most
as many certificate modules compile at once as there are chains. Such an import only orders the
build: nothing from the imported module is used. A module that already imports its predecessor
gets no second import. A row emitted in parts takes the import on its first part (`<row>_p0`),
so the whole row comes after its predecessor.
"""
import os

CHAIN = {}          # module name -> the module before it in its build chain
_chained = set()


def module_name(path):
    """`.../MidRow/R_D24_J300_K7.lean` -> `MidRow.R_D24_J300_K7`."""
    d, f = os.path.split(os.path.abspath(path))
    return "%s.%s" % (os.path.basename(d), os.path.splitext(f)[0])


def chain_import(path):
    """The chain predecessor `path` must import, or None."""
    m = module_name(path)
    key = m[:-3] if m.endswith("_p0") else m
    if key in CHAIN and key not in _chained and (m == key or m.endswith("_p0")):
        _chained.add(key)
        return CHAIN[key]
    return None


def as_module(text, after=None):
    lines = text.split("\n")
    i = 0
    imports = []
    while i < len(lines) and (lines[i].startswith("import ") or not lines[i].strip()):
        if lines[i].startswith("import "):
            name = lines[i][len("import "):].strip()
            if not name or " " in name:
                raise ValueError("unexpected import line: %r" % lines[i])
            imports.append(name)
        i += 1
    if not imports:
        raise ValueError("a generated file must start with its imports")
    if after in imports:
        after = None        # the module's own import of `after` already orders the build
    head = ["module", ""] + ["public import %s" % m for m in imports]
    if after is not None:
        head += ["import %s" % after]
    head += ["", "@[expose] public section", ""]
    if after is not None:
        head += ["-- `%s` is imported only to order the build (see `tools/leanfile.py`); nothing" % after,
                 "-- from it is used here.", ""]
    return "\n".join(head + lines[i:])


def write_module(path, text):
    """Write `text`, as a module, to `path`; return `path`."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(as_module(text, chain_import(path)))
    return path
