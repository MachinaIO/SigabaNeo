import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.GadgetRow

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Gadget Store
variable {C : Context} {r : C.Input} {p : Plan} {x : Ram C} {b : Bank}
  {z : ℕ → Output p C} {s : Shape}

/-- The same digit feeds the public proposal and both correction planes. -/
def edits (p : Plan) (x : Ram C) (z : ℕ → Output p C) (i : ℕ) : List (Write C) :=
  let k := i%p.s.n
  let j := i/p.s.n
  let a := item p (z k) j
  let value := ((x.array 3 0 8 (p.index k j)).add a).clip 64
  ⟨6,8*p.index k j,8,value⟩ :: (List.range p.s.corrections).map fun l ↦
    ⟨3,p.right l+4*p.cell k j,4,Scratch.residue (Plan.primeAt l) a⟩

theorem edits_eq (h : p.Valid) (hx : x.read r = b)
    (hz : ∀ k < p.s.n, (z k).bits r = output p (p.row (Sample.gadgetData p.s b) k))
    (i : ℕ) (hi : i < p.digits*p.s.n) :
    (edits p x z i).map (Write.edit r) = p.edits (Sample.gadgetData p.s b) i := by
  have pos := h.shape.n_pos
  have k := Nat.mod_lt i pos
  have e := item_eq h k (hz _ k) ((Nat.div_lt_iff_lt_mul pos).mpr hi)
  simp only [edits,List.map_cons,List.map_map,Plan.edits,Plan.updates]
  congr 1
  · rw [Write.edit,read_clip,read_add,Ram.read_array,hx,e]
    rfl
  · apply List.map_congr_left
    intro l _
    rw [Function.comp_apply,Write.edit,Scratch.residue_eq,e]
    rfl

def writeAll (u : Buffers) (p : Plan) (x : Ram C) (z : ℕ → Output p C) :=
  let st := worst (x.word 6 p.s.outStatus 4) (report p x z) p.s.n
  Write.store u x (p.digits*p.s.n) (edits p x z) [⟨6,p.s.outStatus,4,st⟩]

theorem writeAll_eq (u : Buffers) (h : p.Valid) (hx : x.read r = b)
    {v : BitVec (Store.offset u 9)} (hb : b = view u v)
    (hz : ∀ k < p.s.n, (z k).bits r = output p (p.row (Sample.gadgetData p.s b) k)) :
    view u ((writeAll u p x z).bits r) =
      u.save (p.image (Sample.gadgetData p.s b) b.memory) := by
  have st := worst_congr (x.word 6 p.s.outStatus 4) (report p x z) p.s.n r
    (b.word 6 p.s.outStatus 4) _ (by rw [Ram.read_word,hx]) (fun k hk ↦ report_eq hx (hz k hk))
  have prior : x.read r = observe b.memory := by rw [hx,observe_memory]
  have data := Write.scatter_eq prior _ (edits_eq h hx hz)
  rw [writeAll,Write.store_eq (hx.trans hb),Write.patch,List.foldl_cons,List.foldl_nil,
    NAND.save_eq _ _ _ (Ram.put_eq data _ _ _ _),st]
  rfl

def process (u : Buffers) (h : p.Valid) :
    Kernel u (fun b ↦ u.save (p.image (Sample.gadgetData p.s b) b.memory)) where
  gates _ a := rows u a p.s.n (row p (wires u a)) (writeAll u p)
  correct _ a r := by
    apply rows_eq _ _ _ _ (fun z ↦ view u z = _)
    intro D d y z hy hz
    apply writeAll_eq u h hy rfl
    intro k hk
    rw [hz _ hk,row_eq h _ _ hk,read_wires]

/-- The basis is public. Track the offset of each suffix in the original
basis to justify the addresses used by that column. -/
def towers (u : Buffers) (h : s.Valid) (xs : List Modulus) (k : ℕ)
    (sub : ∀ t ∈ xs, t ∈ s.basis) (le : k+xs.length ≤ s.count) :
    Kernel u (fun b ↦ (xs.zipIdx k).foldl (fun a e ↦ Sample.gadget s u e.1 e.2 a) b) :=
  match xs with
  | [] => Pass.skip u 0
  | t::ts =>
    have ok : (Sample.gadgetPlan s u t k).Valid :=
      ⟨h,by change k < s.count;rw [List.length_cons] at le;omega,sub _ List.mem_cons_self⟩
    (process u ok).chain (towers u h ts (k+1) (fun _ he ↦ sub _ (List.mem_cons_of_mem _ he))
      (by rw [List.length_cons] at le;omega))

def gadgets (u : Buffers) (h : s.Valid) : Kernel u (Sample.gadgets s u) :=
  towers u h s.basis 0 (fun _ v ↦ v) (Nat.zero_add _).le

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
