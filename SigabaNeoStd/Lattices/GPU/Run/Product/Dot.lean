import SigabaNeoStd.Lattices.GPU.Run.Matrix.Modular
import SigabaNeoStd.Lattices.GPU.Run.Product.Modular

namespace SigabaNeo.Lattices.GPU.Product

/-! The paired output of a single 256-thread-block grid is two independent
row inner products, both sharing the same left argument. This is slotwise
evaluation form, so the multiplication at each slot is in the residue ring. -/

theorem acc_mod (a b : ℕ → UInt64) (n i base d : ℕ) {q r : UInt64}
    (hq : 2^51 ≤ q.toNat) (hQ : q.toNat < 2^57) (hr : r.toNat = reciprocal q.toNat)
    (ha : ∀ k < d, (a (k*n+i)).toNat < q.toNat)
    (hb : ∀ k < d, (b ((base+k)*n+i)).toNat < q.toNat) :
    (acc raw n a b q r i base d).toNat =
      (∑ k ∈ Finset.range d, (a (k*n+i)).toNat*(b ((base+k)*n+i)).toNat) % q.toNat := by
  induction d with
  | zero => simp [acc,raw]
  | succ d ih =>
    have hp : 0 < q.toNat := by omega
    have prev := ih (fun k hk => ha k (by omega)) (fun k hk => hb k (by omega))
    have prod := mul_mod hq hQ hr (ha d (by omega)) (hb d (by omega))
    rw [acc,Finset.sum_range_succ]
    change (Matrix.add q (mul q r _ _) _).toNat = _
    rw [Matrix.add_mod (by omega) (by rw [prod];exact Nat.mod_lt _ hp)
      (by rw [prev];exact Nat.mod_lt _ hp),prod,prev,← Nat.add_mod,Nat.add_comm]

theorem row_dot (a b table : ℕ → UInt64) {n i : ℕ} (hi : i < n) (d : ℕ)
    {side : ℕ} (hs : side < 2)
    (hq : 2^51 ≤ (table (slot i)).toNat) (hQ : (table (slot i)).toNat < 2^57)
    (hr : (table (slot i+1)).toNat = reciprocal (table (slot i)).toNat)
    (ha : ∀ k < d, (a (k*n+i)).toNat < (table (slot i)).toNat)
    (hb : ∀ k < d, (b ((side*d+k)*n+i)).toNat < (table (slot i)).toNat) :
    (paired raw d n a b table (side*n+i)).toNat =
      (∑ k ∈ Finset.range d, (a (k*n+i)).toNat*(b ((side*d+k)*n+i)).toNat) %
        (table (slot i)).toNat := by
  have hpos : (side*n+i) % n = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hrow : (if side*n+i < n then 0 else d) = side*d := by
    interval_cases side <;> simp [hi]
  rw [paired,hpos,hrow]
  exact acc_mod _ _ _ _ _ _ hq hQ hr ha hb

end SigabaNeo.Lattices.GPU.Product
