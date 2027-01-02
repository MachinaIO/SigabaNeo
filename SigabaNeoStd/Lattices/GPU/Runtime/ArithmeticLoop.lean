import SigabaNeoStd.Lattices.GPU.Runtime.Arithmetic

namespace SigabaNeo.Lattices.GPU.Runtime.Arithmetic
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

/-! The two storage paths meet after storing the result. The loop guard
uses the full unsigned grid stride, including the last partial block. -/
open Regs Reduction DoubleWord

local notation "B" => (2^64 : ℕ)

def testReg (o : Op) (narrow : Bool) :=
  match o with
  | .add => if narrow then 82 else 132
  | .sub => if narrow then 80 else 128
  | .neg => if narrow then 69 else 106

def test (s : Shape) (o : Op) {a : ℕ} (p : Invocation a) (L : PtxHeapLayout a 1) (i : ℕ) :=
  let narrow := decide (s.width = 4)
  point (if narrow then o.wide-2 else o.last-1)
    ((testReg o narrow,IntOp.ltU 64 i s.count)::regs s o p L i)

def first (o : Op) : Fin o.arity := ⟨0,by cases o <;> decide⟩

variable {a : ℕ} {s : Shape} {o : Op} {x y : ℕ → ℕ} {p : Invocation a}
  {L : PtxHeapLayout a 1} {P : Machine p.Id} {t : p.Id} {M : Mem}
  {R W : Loc → Prop} {i : ℕ}

theorem back (h : s.Valid) (d : Device p P L o.code) (bound : i < B) :
    Through P t R W M (test s o p L i) M (head s o p L i) := by
  have eq := IntOp.lt_branch bound (h.bound.trans (by decide : 2^62 < B))
  unfold head
  split
  · rename_i b
    have take := congrArg some (eq.trans (decide_eq_true b))
    rcases h.width with w|w <;> simp only [loopPC,test,w,decide_true,decide_false,
      show (8:ℕ) ≠ 4 by decide,ite_true,ite_false,Bool.false_eq_true] <;>
      cases o <;> refine through (path:=.branch true .stop) (d.code t) ?_ <;>
      exact path%[take,rfl,rfl,kept% 10]
  · rename_i b
    have leave := congrArg some (eq.trans (decide_eq_false b))
    rcases h.width with w|w
    · simp only [test,w,decide_true,ite_true]
      cases o <;> refine through (path:=.branch false (.branch true .stop)) (d.code t) ?_ <;>
        exact path%[leave,rfl,rfl,rfl,True.intro]
    · simp only [test,w,show (8:ℕ) ≠ 4 by decide,decide_false,Bool.false_eq_true,ite_false]
      cases o <;> refine through (path:=.branch false .stop) (d.code t) ?_ <;>
        exact path%[leave,rfl,rfl,True.intro]

section
variable {L : PtxHeapLayout o.arity 1} {P : Machine (argument s o x y).Id}
  {t : (argument s o x y).Id}

theorem body (h : s.Valid) (d : Device (argument s o x y) P L o.code)
    (hi : i < s.count) (r : Accesses P.init M R)
    (own : ∀ l, bytes 6 (s.width*i) s.width l → W l) :
    let p := argument s o x y
    Through P t R W M (head s o p L i)
      (Word.put M 6 (s.width*i) s.width (word s o x y i)) (test s o p L (i+p.step)) := by
  have u := source (d.io t) r
  have k := Regs.limb h (hi.trans (h.bound.trans (by decide : 2^62 < B)))
  have readFirst := u.input (first o)
  have readInv := Regs.move
    (u.scalar (s:=s) (args:=[]) rfl (s.has_hi [] (h.limb i)))
    ((inverseAddr_eq L.paramsAddr s.limbs (modWord (divWord i s.degree (inverse s.degree)) s.limbs (inverse s.limbs))).trans (by rw [k]))
  have readQ := Regs.move (u.scalar (s:=s) (args:=[]) rfl (s.has_q [] (h.limb i)))
    ((qAddr_eq L.paramsAddr (modWord (divWord i s.degree (inverse s.degree)) s.limbs (inverse s.limbs))).trans (by rw [k]))
  have right (j : ℕ) (width : s.width = 2^j) (small : j ≤ 3) (two : 1 < o.arity) :
      ∃ k : Fin o.arity, k.val = 1 ∧ Load (P.env t) R M (.sp .global) (2^j)
        (IntOp.ptr (L.inAddrs k) i j) (s.atWord y i) :=
    ⟨⟨1,two⟩,rfl,u.readAt (v:=s.matrix y) _ rfl hi width small⟩
  have inc' := Regs.succ (p:=argument s o x y) hi h.bound
  have inc := congrArg some inc'
  have cmp := congrArg some (congrArg (fun z => IntOp.ltU 64 z s.count) inc')
  dsimp only
  rw [head,ite_eq_left hi]
  have widths : s.width = 2^2 ∨ s.width = 2^3 := h.width
  let after := Word.put M 6 (s.width*i) s.width (word s o x y i)
  have loadX (j : ℕ) (w : s.width = 2^j) (le : j ≤ 3) :=
    u.readAt (j:=j) (v:=s.matrix x) (first o) rfl hi w le
  have save (j : ℕ) (w : s.width = 2^j) (small : j = 2 ∨ j = 3) :=
    storeAt (d.io t) (i:=i) (j:=j) hi w small own (sp:=.generic) (.inl rfl) M (word s o x y i)
  cases o <;> rcases widths with width|width
  all_goals
    first
    | have readX := loadX 2 width (by decide)
      have store := save 2 width (.inl rfl)
      have yes : s.width = 4 := width
      rw [loopPC,ite_eq_left yes,test,decide_eq_true yes]
    | have readX := loadX 3 width (by decide)
      have store := save 3 width (.inr rfl)
      have no : s.width ≠ 4 := by omega
      rw [loopPC,ite_eq_right no,test,decide_eq_false no]
  · obtain ⟨k,hk,Y⟩ := right 2 width (by decide) (by decide)
    have atRight := u.input k
    rw [hk] at atRight
    refine through (path := .block 52
        [.load (L.inAddrs (first .add)),.load (s.atWord x i),
         .load (Barrett.reciprocal (s.q i)/B),.load (s.q i%B),
         .load (L.inAddrs k),.load (s.atWord y i),.store after] .stop) (d.code t) ?_
    exact path%[19,readFirst,3,readX,readInv,1,readQ,5,atRight,2,Y,13,store,
      2,rfl,rfl,cmp,inc,kept% 9]
  · obtain ⟨k,hk,Y⟩ := right 3 width (by decide) (by decide)
    have atRight := u.input k
    rw [hk] at atRight
    refine through (path := .block 52
        [.load (L.inAddrs (first .add)),.load (s.atWord x i),
         .load (Barrett.reciprocal (s.q i)/B),.load (s.q i%B),
         .load (L.inAddrs k),.load (s.atWord y i),.store after] .stop) (d.code t) ?_
    exact path%[19,readFirst,3,readX,readInv,1,readQ,5,atRight,2,Y,13,store,
      2,rfl,rfl,cmp,inc,kept% 9]
  · obtain ⟨k,hk,Y⟩ := right 2 width (by decide) (by decide)
    have atRight := u.input k
    rw [hk] at atRight
    refine through (path := .block 50
        [.load (L.inAddrs (first .sub)),.load (s.atWord x i),
         .load (Barrett.reciprocal (s.q i)/B),.load (s.q i%B),
         .load (L.inAddrs k),.load (s.atWord y i),.store after] .stop) (d.code t) ?_
    exact path%[19,readFirst,3,readX,readInv,1,readQ,5,atRight,2,Y,11,store,
      2,rfl,rfl,cmp,inc,kept% 9]
  · obtain ⟨k,hk,Y⟩ := right 3 width (by decide) (by decide)
    have atRight := u.input k
    rw [hk] at atRight
    refine through (path := .block 50
        [.load (L.inAddrs (first .sub)),.load (s.atWord x i),
         .load (Barrett.reciprocal (s.q i)/B),.load (s.q i%B),
         .load (L.inAddrs k),.load (s.atWord y i),.store after] .stop) (d.code t) ?_
    exact path%[19,readFirst,3,readX,readInv,1,readQ,5,atRight,2,Y,11,store,
      2,rfl,rfl,cmp,inc,kept% 9]
  · refine through (path := .block 39
        [.load (L.inAddrs (first .neg)),.load (s.atWord x i),
         .load (Barrett.reciprocal (s.q i)/B),.load (s.q i%B),
         .store after] .stop) (d.code t) ?_
    exact path%[19,readFirst,3,readX,readInv,1,readQ,9,store,
      2,rfl,rfl,cmp,inc,kept% 9]
  · refine through (path := .block 39
        [.load (L.inAddrs (first .neg)),.load (s.atWord x i),
         .load (Barrett.reciprocal (s.q i)/B),.load (s.q i%B),
         .store after] .stop) (d.code t) ?_
    exact path%[19,readFirst,3,readX,readInv,1,readQ,9,store,
      2,rfl,rfl,cmp,inc,kept% 9]


theorem iteration (h : s.Valid) (d : Device (argument s o x y) P L o.code)
    (hi : Jobs.Active t i) :
    let p := argument s o x y
    (Jobs.linear (p:=p) rfl).Iteration P t (result s o x y) 0 i
      (head s o p L i) (head s o p L (i+p.step)) := by
  intro p
  apply Jobs.single (v:=word s o x y i) hi hi.1 rfl
  · rw [word_eq h];rfl
  · intro M r own
    have c : i < 2^62 := lt_trans hi.1 h.bound
    have := (argument s o x y).step_lt
    exact (body h d hi.1 r own).chain (back h d (by omega))

end

theorem correct (s : Shape) (o : Op) (x y : ℕ → ℕ) (h : s.Valid)
    (fits : (argument s o x y).Fits) :
    (argument s o x y).Correct o.image (result s o x y) := by
  have dec : decodePtx o.image = some o.program := by
    cases o
    · exact matrixAdd_ptx_decoded
    · exact matrixSub_ptx_decoded
    · exact matrixNeg_ptx_decoded
  refine Invocation.certify (ntt:=false) dec
    (by cases o <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩) (by cases o <;> rfl)
    h.count fits ?_
  intro P L d
  let g := Jobs.linear (p:=argument s o x y) rfl
  refine Jobs.grid (g:=g) d (by cases o <;> rfl) h.count (.inl rfl) (fun t => ?_)
  apply Jobs.loop (head:=head s o (argument s o x y) L) d h.count o.exit
    (boot h rfl d (g.initialAccess _ _))
  · intro k hk
    exact ite_eq_right (Nat.not_lt_of_le hk)
  · exact fun _ hi => iteration h d hi

end SigabaNeo.Lattices.GPU.Runtime.Arithmetic
