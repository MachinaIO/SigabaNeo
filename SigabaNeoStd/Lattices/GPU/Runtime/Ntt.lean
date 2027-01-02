import SigabaNeoStd.Lattices.GPU.Runtime.NttBlock

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9300000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

/-! Assemble the final little-endian image, one whole CTA at a time.
Every byte outside the output keeps the value in the initial heap. -/
def image (v : Input) (M : Mem) :=
  Word.paint M 6 0 v.s.width (fun i => decide (i < v.s.count)) v.value

theorem allWords (h : Valid v) (M : Mem) (hi : i < v.s.count) :
    Word.At (image v M) 6 (v.s.width*i) v.s.width (v.value i) := by
  refine ⟨result_lt h _ _,fun j hj => ?_⟩
  have hit := Word.paint_eq (M:=M) (k:=6) (b:=0) (w:=v.s.width) (f:=v.value)
    (select:=fun i => decide (i < v.s.count)) (i:=i) (decide_eq_true hi)
    (.heap 6 (v.s.width*i+j)) ⟨j,hj,by simp⟩
  rw [image,← hit,zero_add]
  exact Word.hit _ _ _ _ _ hj

theorem imageOutside (h : Valid v) (M : Mem) (l : Loc) (no : ∀ c, ¬v.writes c l) :
    image v M l = M l := by
  apply Word.paint_miss _ _ h.width
  intro i hi a
  have ix : i < v.s.count := of_decide_eq_true hi
  rw [v.count] at ix
  have p := Coord.unpack ix h.shape.degree
  have j := Nat.mod_lt i h.shape.degree
  have bound := Nat.mod_lt (i/v.n) h.blocks
  let c : v.BlockId := ⟨i/v.n%v.call.blocks,by have := v.call.grid_eq;omega⟩
  refine no c ⟨_,⟨p,rfl⟩,_,j,?_⟩
  have eq : v.index (i/v.n) (i%v.n) = i := by rw [Input.index,mul_comm,Nat.div_add_mod]
  rw [zero_add] at a
  unfold Input.cell
  rw [eq];exact a

theorem full (h : Valid v) (d : Device v.call P L code true) :
    Total P 1 (fun z => Ended P z ∧ z.mem = image v P.init) (initial P) := by
  apply PtxSym.Block.collect (W:=v.writes) (R:=fun c => access (v.writes c))
  · rintro c b l ⟨p,a,row⟩ ((free|other)|other)
    · exact (row_free row free).elim
    all_goals
      obtain ⟨k,hk,brow⟩ := other
      obtain rfl := row_unique row brow
      exact Fin.ext (a.2.symm.trans hk.2)
  · rintro _ _ ⟨_,_,_,_,_,_,rfl⟩;rfl
  · exact imageOutside h _
  · intro c
    obtain ⟨M,past,f,go,finished⟩ := block h d c
    refine ⟨⟨f,M⟩,go,fun i => ⟨?_,(finished i).safe⟩,?_⟩
    · rw [d.code];exact (finished i).pc
    · rintro l ⟨p,a,i,hi,hl⟩
      exact Word.eq_on (past p a a.1 i hi) (allWords h P.init (h.index a.1 hi))
        (value_at h p hi).symm l hl

theorem read (h : Valid v) (d : Device v.call P L code true) {X : State v.call.Id}
    (eq : X.mem = image v P.init) :
    Readback X v.call.call.outputBytes 0 (fun _ => (v.call.output v.value).encode) := by
  refine ⟨fun j hj => ?_,fun k => ⟨Buffer.size_encode _,?_⟩⟩
  · rw [eq];exact (d.zero j hj).trans (by simp [bits])
  · fin_cases k
    intro b hb
    change b < v.s.width * v.s.count at hb
    have ix : b/v.s.width < v.s.count := Coord.unpack (by rwa [mul_comm]) h.width
    have bit := Nat.mod_lt b h.width
    have bytes := Buffer.byte (v:=v.call.output v.value) ix bit
    have x : (v.call.output v.value).get (b/v.s.width) = v.value (b/v.s.width) :=
      Nat.mod_eq_of_lt (result_lt h _ _)
    rw [x] at bytes
    change ((v.call.output v.value).encode.data.getD
      (v.s.width*(b/v.s.width)+b%v.s.width) 0).toNat = _ at bytes
    rw [Nat.div_add_mod] at bytes
    have a := (allWords h P.init ix).2 _ bit
    rw [Nat.div_add_mod] at a
    rw [eq,bytes]
    exact a

/-- Execution of the decoded in-place transform, including the grid-stride
row loop, for either direction and either coefficient width. -/
theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct nttArt v.value := by
  refine Invocation.certify (ntt:=true) ntt_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.work fits ?_
  intro P L d
  exact (full h d).mono (fun _ ok => ⟨ok.1,read h d ok.2⟩)


end SigabaNeo.Lattices.GPU.Runtime.Ntt
