# Vendored Lachesis PTX Semantics and FloatLib Format Catalog

This directory contains a self-contained Lean `v4.36.0-rc2` port of the Lachesis PTX parser
(`Front/`) and weak-memory execution model (`Model/`) together with the required FloatLib
binary interchange format definitions (`FloatLib/`), with zero runtime patching scripts:

- **Lachesis upstream:** `https://github.com/builtin-pb/lachesis.git`
  commit `bf40794a187f21ede9e3550bc983d5f448fa6117`
- **FloatLib upstream:** `https://github.com/lean-dojo/FloatLib.git`
  commit `acba2057e452f32f4ed4f06bb0adbeda5342ba92`
