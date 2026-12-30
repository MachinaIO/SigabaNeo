# Vendored Lachesis PTX Semantics and FloatLib Format Catalog

This is the Lean v4.36.0-rc2 port from SigabaNeo commit
`94d88e0c970ef99ee9281e15d1ac607f841deac3`. It includes the
[PTX parser](Front/README.md), [execution model](Model/README.md) and
the FloatLib binary interchange formats used by the model.

The upstream guides describe the original project. This copy uses local
module paths and extends integer instructions with carry. It is part of
the standard library. See [the GPU guide](../../../docs/GPU.md#execution-models)
for the precise scope of each execution model and its use in the certificates.

The pinned upstream sources are [Lachesis at bf40794](https://github.com/builtin-pb/lachesis/tree/bf40794a187f21ede9e3550bc983d5f448fa6117)
and [FloatLib at acba205](https://github.com/lean-dojo/FloatLib/tree/acba2057e452f32f4ed4f06bb0adbeda5342ba92).
