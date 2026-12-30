import SigabaNeoStd.GPU.PTX.Decode.Index
/-! The final register pass concatenates many arrays. Reassociate the
emitted chunks and map over their lists once to bound kernel reduction. -/
namespace PtxSym.Normalize
open Lachesis Lachesis.Front

def joined (first : ReadBodyAcc) (chunks : List Chunk) : ReadBodyAcc :=
  let (frames, blocks, nb, nx, vns, lits, code, labels, tables, keys, kts) := first
  (frames, blocks, nb, nx, vns,
    (lits.toList ++ chunks.flatMap (·.lits.toList)).toArray,
    (code.toList ++ chunks.flatMap (·.code.toList)).toArray,
    labels ++ chunks.flatMap (·.labels), tables, keys, kts)

theorem join_eq {last : ReadBodyAcc} (first : ReadBodyAcc) (chunks : List Chunk)
    (h : last = chunks.foldl extend first) : last = joined first chunks := by
  subst last
  induction chunks generalizing first with
  | nil => simp [joined]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [joined, extend, List.append_assoc]

theorem map_eq {α β : Type} :
    @Array.map α β = fun f xs => (xs.toList.map f).toArray := by
  funext f xs
  apply Array.ext'
  simp
end PtxSym.Normalize
