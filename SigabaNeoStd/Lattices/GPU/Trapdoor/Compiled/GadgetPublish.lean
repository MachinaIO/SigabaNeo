import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPlanes

/-! # Publishing a complete column with one or two correction planes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Stride

set_option maxRecDepth 67000
set_option maxHeartbeats 9000000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

private def mainWord (x : ℕ) :=
  let r142 := AluOp.apply (.mulHi 64 true) [4919131750545854593,x].reverse
  let r143 := AluOp.apply (.shr 64 false) [63,r142].reverse
  let r144 := AluOp.apply (.shr 64 true) [29,r142].reverse
  let r145 := AluOp.apply (.add 64) [r143,r144].reverse
  let r146 := AluOp.apply (.mulLo 64) [2013265921,r145].reverse
  let r147 := AluOp.apply (.sub 64) [r146,x].reverse
  let r148 := AluOp.apply (.add 64) [2013265921,r147].reverse
  let r149 := AluOp.apply (.mulHi 64 true) [4919131750545854593,r148].reverse
  let r150 := AluOp.apply (.shr 64 false) [63,r149].reverse
  let r151 := AluOp.apply (.shr 64 false) [29,r149].reverse
  let r152 := AluOp.apply (.add 64) [r150,r151].reverse
  let r153 := AluOp.apply (.mulLo 64) [2013265921,r152].reverse
  let r154 := AluOp.apply (.sub 64) [r153,r148].reverse
  r154

private def auxWord (x : ℕ) :=
  let r163 := AluOp.apply (.mulHi 64 true) [10931403889498600535,x].reverse
  let r164 := AluOp.apply (.add 64) [x,r163].reverse
  let r165 := AluOp.apply (.shr 64 false) [63,r164].reverse
  let r166 := AluOp.apply (.shr 64 true) [30,r164].reverse
  let r167 := AluOp.apply (.add 64) [r165,r166].reverse
  let r168 := AluOp.apply (.mulLo 64) [1811939329,r167].reverse
  let r169 := AluOp.apply (.sub 64) [r168,x].reverse
  let r170 := AluOp.apply (.add 64) [1811939329,r169].reverse
  let r171 := AluOp.apply (.mulHi 64 true) [10931403889498600535,r170].reverse
  let r172 := AluOp.apply (.add 64) [r170,r171].reverse
  let r173 := AluOp.apply (.shr 64 false) [63,r172].reverse
  let r174 := AluOp.apply (.shr 64 false) [30,r172].reverse
  let r175 := AluOp.apply (.add 64) [r173,r174].reverse
  let r176 := AluOp.apply (.mulLo 64) [1811939329,r175].reverse
  let r177 := AluOp.apply (.sub 64) [r176,r170].reverse
  r177

private theorem asMain (x : ℕ) : mainWord x = Residue.residue false x := by
  simp only [mainWord,Residue.residue,Residue.remainder,Residue.multiple,Residue.quotient,
    Residue.upper,Residue.factor,Residue.shift,Plane.prime,Bool.false_eq_true,ite_false,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append]

private theorem asAux (x : ℕ) : auxWord x = Residue.residue true x := by
  simp only [auxWord,Residue.residue,Residue.remainder,Residue.multiple,Residue.quotient,
    Residue.upper,Residue.factor,Residue.shift,Plane.prime,ite_true,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append]

theorem storeDigit (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n) (hj : j < p.digits)
    (d : p.valueAt M k j x) (prop : Word.At M 3 (0+8*p.index k j) 8 y)
    (out : p.emitted N k j x y) :
    Moves (p.prog heap) u (access p.common (p.column k) j) (p.writes k j) M N
      (p.outputAt k j) (p.outputAt k (j+1)) := by
  have hc : Screen.At .gadget (p.prog heap) u := rfl
  have args := arguments f.valid f.placed f.regions u
  have allow : ∀ l, Word.Param l → access p.common (p.column k) j l :=
    fun _ a => .inl (.inl a)
  have c := p.s.corrections_range
  have mainP := storePlane f u hk hj d.1 out (b:=false) c.1
  rw [← asMain] at mainP
  have dst := write f u hk hj rfl out.1
  apply Moves.after _ (increment f hc hk hj)
  rw [outputAt,ite_eq_left hj]
  by_cases one : p.s.corrections = 1
  · have go : taken (bit (Cmp.ne.on 32 true p.s.corrections 2)) = true := by rw [one];rfl
    refine moves (path:=.read
          (.block 21 [.load y,
            .load x,
            .load p.s.stride,
            .load p.s.n] .stop)
        (.send (p.residue k j 0) true (.read
          (.block 2 [.load p.s.corrections] (.branch true
          (.block 1 [] .stop)))
        (.send (p.column k j) false .stop)))) hc (onePlane one) ?_
    exact path%[loadProposal f u hk hj prop,loadDigit f u hk hj d,13,args.stride.transport allow f.args,
      args.n.transport allow f.args,4,rfl,mainP,fun _ a => freePlane a,args.corrections.transport allow f.args,1,
      congrArg some go,1,rfl,dst,True.intro,rfl,kept% 9]
  have two : p.s.corrections = 2 := by omega
  have go : taken (bit (Cmp.ne.on 32 true p.s.corrections 2)) = false := by rw [two];rfl
  have auxP := storePlane f u hk hj d.1 out (b:=true) (by rw [two];decide)
  rw [← asAux] at auxP
  refine moves (path:=.read
        (.block 21 [.load y,
          .load x,
          .load p.s.stride,
          .load p.s.n] .stop)
      (.send (p.residue k j 0) true (.read
        (.block 2 [.load p.s.corrections] (.branch false
        (.block 21 [.load p.s.stride,
          .load p.s.n] .stop)))
      (.send (p.residue k j 1) false (.read
        (.block 1 [] .stop)
      (.send (p.column k j) false .stop)))))) hc (twoPlanes two) ?_
  exact path%[loadProposal f u hk hj prop,loadDigit f u hk hj d,13,args.stride.transport allow f.args,
    args.n.transport allow f.args,4,rfl,mainP,fun _ a => freePlane a,args.corrections.transport allow f.args,1,
    congrArg some go,15,args.stride.transport allow f.args,args.n.transport allow f.args,4,rfl,auxP,True.intro,
    1,rfl,dst,True.intro,rfl,kept% 9]

def published (p : Plan) (N : Mem) (k : ℕ) (d y : ℕ → ℕ) :=
  ∀ j < p.digits, p.emitted N k j (d j) (y (p.index k j))

theorem publishAll (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n)
    {d y : ℕ → ℕ} (digits : p.blockAt M k d) (prop : ArrayAt M 3 0 8 p.s.coords y)
    (out : p.published N k d y) (h : Live s (p.accumulated k 119)) :
    ∃ z, Lane (p.prog heap) u (p.reading k) M N s z (p.regionOf k) ∧
      Maximum.halt (p.prog heap) u z := by
  obtain ⟨a,r,ha⟩ := (outputStart f u hk).receive h N
  have step (j : ℕ) (hj : j < p.digits) := storeDigit f u hk hj (digits j hj)
    (prop _ (f.valid.tile hk hj).2) (out j hj)
  obtain ⟨b,l,hb⟩ := (independent f.valid hk).loop (by decide : 0 < 1)
    (fun j z => Live z (p.outputAt k j)) (fun z => Live z done) step
    (fun j hj _ hv => by rwa [outputAt,ite_eq_right (not_lt.mpr hj)] at hv) ha
  rw [columns_eq,writes_eq] at l
  obtain ⟨z,ex,hz⟩ := exit (p:=p) (heap:=heap) (u:=u) (M:=M) (N:=N) hb
  exact ⟨z,(r.read fun _ => Or.inl).before (l.pureEnd ex),hz⟩

theorem publishZero (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n)
    {y : ℕ → ℕ} (prop : ArrayAt M 3 0 8 p.s.coords y)
    (out : p.published N k (fun _ => 0) y) (h : Live s (p.accumulated k 108)) :
    ∃ z, Lane (p.prog heap) u (p.reading k) M N s z (p.regionOf k) ∧
      Maximum.halt (p.prog heap) u z := by
  obtain ⟨a,pre,ha⟩ := clear f hk u h
  have rest : ArrayAt (p.cleared M k) 3 0 8 p.s.coords y := by
    intro i hi
    apply (prop i hi).agree
    rintro _ ⟨_,_,rfl⟩
    apply cleared_outside
    rintro ⟨_,_,_,_,e⟩
    cases e
  obtain ⟨z,last,hz⟩ := publishAll (f.update (stable.cleared _ _ _)) u hk
    (zeroed p M k) rest out ha
  have full := Spec.seq pre last (fun _ _ h => cleared_outside h)
    (fun _ h n => False.elim (n (columns_sub h)))
  have eq : (fun l => p.columns k l ∨ p.regionOf k l) = p.regionOf k :=
    funext fun _ => propext ⟨Or.rec columns_sub id,Or.inr⟩
  rw [eq] at full
  exact ⟨z,full.inputs (fun _ a => a.elim False.elim id),hz⟩

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
