import ExpLUT.InitLift

/-! Reconstruct whole words in either memory image from every output
slot, including the second write to the message slot. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

theorem pack_exact {n v a : Nat} {u : ByteMemory} (small : v < 256^n)
    (h : ∀ k < n, u (a+k) = some (byteOf v k)) : pack n u a = v := by
  induction n generalizing v a with
  | zero => change 0 = v; simp at small; omega
  | succ n ih =>
    have ht : v/256 < 256^n :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (by rwa [pow_succ] at small)
    have rest (j : Nat) (hj : j < n) : u (a+1+j) = some (byteOf (v/256) j) := by
      rw [show a+1+j = a+(j+1) by omega,h _ (by omega)]
      congr 1
      apply Fin.ext
      change v / 2^(8*(j+1)) % 2^8 = v / 256 / 2^(8*j) % 2^8
      rw [Nat.div_div_eq_div_mul,Nat.mul_succ, Nat.add_comm (8*j),pow_add]
      rfl
    rw [pack_succ,ih ht rest,show u a = some (byteOf v 0) from h 0 (by omega)]
    change v / 1 % 256 + 256*(v/256) = v
    rw [Nat.div_one]
    exact Nat.mod_add_div _ _

def Small (z : Data) := ∀ b u, z.words b u < B

theorem Small.exec {z : Data} (h : Small z) (p : Args) (a : Act) : Small (z.exec p a) := by
  cases a <;> simp only [Data.exec]
  all_goals try exact h
  case narrow e b u hh => cases hh <;> exact h
  case save d v hh => cases hh <;> exact h
  case skip f d b u hh => cases hh <;> split <;> exact h
  intro b u
  simp only [Data.write,changeWord]
  split
  · exact Nat.mod_lt _ (by decide)
  exact h _ _

theorem Launch.small (g : Launch) (i : Nat) (h : ∀ b u, g.input b u < B) :
    Small (g.numeric i) := by
  rw [numeric_eq]
  let c := g.cfg i
  change Small (circuit c g.body.toArray g.args (ceiling g.a) (start c) (seed g.a g.args i g.input))
  have H : ∀ l : List Act, ∀ x, Small x → Small (l.foldl (fun u a => u.exec g.args a) x) := by
    intro l
    induction l with
    | nil => exact fun x e => e
    | cons a _ ih => exact fun x e => ih _ (e.exec _ a)
  have bound := H (generate c g.body.toArray (ceiling g.a) (start c) [])
    (seed g.a g.args i g.input) h
  rw [generate_ok] at bound
  exact bound

theorem mem_plan {c : Context} {d : PEArray} {j : Nat} (hd : d ∈ c.ranges)
    (hi : c.i < d.count) (hj : j < d.width/8) :
    (c.dest,d.base+c.i*d.stride+8*j) ∈ plan c := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hd
  have mem : (d,k) ∈ c.ranges.zipIdx := by rw [List.mem_zipIdx_iff_getElem?];exact hk
  have row : (c.dest,d.base+c.i*d.stride+8*j) ∈ slotList c d := by
    rw [slotList,ite_eq_left hi]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr hj,rfl⟩
  refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
  dsimp only
  split
  · exact List.mem_append_left _ row
  exact row

theorem range_count {c : Context} {r : PEArray} (mem : r ∈ c.ranges) :
    r.count ≤ c.a.n := by
  rcases c with ⟨⟨t,b⟩,_,_,_,_,_⟩
  cases t <;> cases b <;>
    simp [Context.ranges,Mode.n,Mode.L,Mode.rows,List.range_succ] at * <;>
    grind

namespace Launch

def At (g : Launch) (u : Bytes) (i a w : Nat) :=
  w < B ∧ word (stored g.p.heap u) a = w ∧ word (snapshot g.p.heap u) a = w ∧
  ∀ k < 8, g.owns i (a+k) ∧ stored g.p.heap u (a+k) = some (byteOf w k) ∧
    snapshot g.p.heap u (a+k) = some (byteOf w k)

def number (g : Launch) (i a : Nat) :=
  (g.numeric i).words (g.cfg i).dest (a-g.a.origin g.p)

def Complete (g : Launch) (u : Bytes) :=
  ∀ d ∈ g.out, ∀ i < d.count, ∀ j < d.width/8,
    let a := d.base+i*d.stride+8*j
    g.At u i a (g.number i a)

theorem Published.complete {g : Launch} {u m : Bytes} (pub : g.Published m u)
    (small : ∀ b v, g.input b v < B) : g.Complete u := by
  intro d hd i hi j hj
  let c := g.cfg i
  have eq : c.dest.base g.args = g.a.origin g.p := by
    simp only [c,cfg,context,variant,Context.dest,args,Mode.origin]
    cases g.a.task <;> rfl
  have tr : g.out = c.ranges.map (addBase (c.dest.base g.args)) :=
    translate _ _ _ rfl
  rw [tr] at hd
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hd
  have le : r.count ≤ g.a.n := by
    change r ∈ c.ranges at mem
    change r.count ≤ c.a.n
    exact range_count mem
  let v := r.base+i*r.stride+8*j
  have cells := pub.outputs i (Nat.lt_of_lt_of_le hi le) _ _ (mem_plan mem hi hj)
  change ∀ k < 8, g.owns i (c.dest.base g.args+v+k) ∧
    stored g.p.heap u (c.dest.base g.args+v+k) = some (byteOf ((g.output i).words c.dest v) k) ∧
    snapshot g.p.heap u (c.dest.base g.args+v+k) = some (byteOf ((g.output i).words c.dest v) k) at cells
  rw [← numeric_eq] at cells
  have hb := g.small i small c.dest v
  dsimp only [addBase,number]
  rw [Nat.add_assoc (c.dest.base g.args),Nat.add_assoc (c.dest.base g.args),← eq,
    Nat.add_sub_cancel_left]
  exact ⟨hb, pack_exact (n := 8) hb (fun k hk => (cells k hk).2.1),
    pack_exact (n := 8) hb (fun k hk => (cells k hk).2.2),cells⟩

end Launch

end Verify
end ExpLUT.InitPTX
