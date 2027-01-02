import SigabaNeoStd.Lattices.GPU.Runtime.PackLoop

namespace SigabaNeo.Lattices.GPU.Runtime.Pack
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4800000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

theorem valid (v : Input) (L : PtxHeapLayout 1 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 18⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have isx := u.header (j:=8) args rfl (inverse_lt v.s.stride)
  have nb := u.byScale (j:=0) args rfl h.small
  have enc := u.byScale (j:=2) args rfl (bool_lt v.encoded)
  have packed := u.byScale (j:=1) args rfl (bool_lt v.packed)
  have nz := congrArg some ((zero64 h.small).trans (decide_eq_false (Nat.ne_of_gt h.bits)))
  have len := congrArg some (Regs.stride h.shape)
  have cmp := Regs.guard t (size_eq h) h.limit
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,
     .load (inverse v.s.degree),.load (inverse v.s.limbs),.load v.s.limbs,.load v.s.degree,
     .load v.bits,.load v.s.cols,.load v.s.rows]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    refine through (path:=.block 25 reads (.branch false
      (.block 8 [.load v.encoded.toNat,.load v.s.width] (.branch false
      (.block 4 [.load (inverse v.s.stride),.load v.packed.toNat] .stop))))) (d.code t) ?_
    exact path%[p0,p1,p2,1,idg,il,limbs,degree,4,nb,7,cols,rows,3,enter,enc,word,6,nz,isx,packed,2,
      rfl,rfl,ix,count,stride,len,kept% 14]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 183 by unfold Input.cycle;rfl]
    refine through (path:=.block 25 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,idg,il,limbs,degree,4,nb,7,cols,rows,3,leave,rfl,rfl,True.intro]

def address (v : Input) (param i : ℕ) :=
  let a := plus (low v.s.limbs 3) 12
  let j := plus (plus a (scaled (v.s.limb i) 1)) (v.payload i)
  offset (plus param (scaled j 3)) 0

theorem address_eq (v : Input) (param i : ℕ) :
    address v param i =
      offset param (8*(9+3*v.s.limbs+(3+(2*v.s.limb i+v.payload i)))) := by
  simp only [address,offset_eq,plus_eq,scaled_eq (by decide : 1 ≤ 64),
    scaled_eq (by decide : 3 ≤ 64),low_eq,base,Nat.add_zero,Nat.mod_mod,Nat.add_mod_mod,
    Nat.mod_add_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem codeword {e : Env Reg Loc} (h : Valid v) (i : ℕ) (enc : v.encoded = true)
    (u : Source v.call L e M R) :
    Load e R M (.sp .global) 8 (address v L.paramsAddr i) (v.value i) := by
  let a := 2*v.s.limb i+v.payload i
  have b := payload_lt h enc i
  have k := h.shape.limb i
  have bd : a < 2*v.s.limbs := by unfold a;omega
  have pos : v.args[3+a]? = some (v.value i) := by
    rw [Input.args,ite_eq_left enc,List.getElem?_append_right (by simp),List.getElem?_ofFn,
      Input.value,ite_eq_left enc]
    simp only [List.length_cons,List.length_nil,show 3+a-(0+1+1+1) = a by omega,
      bd,dite_true]
    rfl
  have lim : v.value i < B := by
    rw [Input.value,ite_eq_left enc,Input.repr,show (2*v.s.limb i+v.payload i)/2 =
      v.s.limb i by omega]
    exact (Nat.mod_lt _ (h.shape.q i).1).trans_le (h.shape.q i).2
  exact move (u.arg (s:=v.s) rfl pos lim) (address_eq v L.paramsAddr i)

theorem finish (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M (done v L i (v.payload i))
      (Word.put M 6 (v.s.width*i) v.s.width (v.value i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  have w := isFour h.shape.width_lt
  let after := Word.put M 6 (v.s.width*i) v.s.width (v.value i)
  rcases h.shape.width with width|width
  · have narrow := congrArg some (w.trans (decide_eq_true width))
    have put := storeAt (d.io t) hi (j:=2) width (.inl rfl) own
      (sp:=.generic) (.inl rfl) M (v.value i)
    cases e : v.encoded
    · have skip := congrArg some ((flag v.encoded).trans (decide_eq_true e))
      have eq : v.value i = v.payload i := ite_eq_right (by simp [e])
      rw [eq] at put
      refine through (path:=.block 1 [] (.branch true (.block 2 [.load (L.outAddrs 0)]
        (.branch true (.block 3 [.store after] (.branch true (.block 2 []
        .stop))))))) (d.code t) ?_
      unfold after
      rw [eq]
      exact path%[1,skip,u.output,1,narrow,2,put,rfl,2,rfl,rfl,kept% 19]
    · have skip := congrArg some ((flag v.encoded).trans (decide_eq_false (by simp [e])))
      have load := codeword h i e u
      refine through (path:=.block 1 [] (.branch false
        (.block 8 [.load (v.value i),.load (L.outAddrs 0)] (.branch true (.block 3 [.store after]
        (.branch true (.block 2 [] .stop))))))) (d.code t) ?_
      exact path%[1,skip,5,load,u.output,1,narrow,2,put,rfl,2,rfl,rfl,kept% 19]
  · have narrow := congrArg some (w.trans (decide_eq_false (by omega)))
    have put := storeAt (d.io t) hi (j:=3) width (.inr rfl) own
      (sp:=.generic) (.inl rfl) M (v.value i)
    cases e : v.encoded
    · have skip := congrArg some ((flag v.encoded).trans (decide_eq_true e))
      have eq : v.value i = v.payload i := ite_eq_right (by simp [e])
      rw [eq] at put
      refine through (path:=.block 1 [] (.branch true (.block 2 [.load (L.outAddrs 0)]
        (.branch false (.branch true (.block 5 [.store after] .stop)))))) (d.code t) ?_
      unfold after
      rw [eq]
      exact path%[1,skip,u.output,1,narrow,rfl,2,put,2,rfl,rfl,kept% 19]
    · have skip := congrArg some ((flag v.encoded).trans (decide_eq_false (by simp [e])))
      have load := codeword h i e u
      refine through (path:=.block 1 [] (.branch false
        (.block 8 [.load (v.value i),.load (L.outAddrs 0)] (.branch false (.branch true
        (.block 5 [.store after] .stop)))))) (d.code t) ?_
      exact path%[1,skip,5,load,u.output,1,narrow,rfl,2,put,2,rfl,rfl,kept% 19]

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (v.value i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  refine (beginBits h d hi r).chain ((loop h d hi r le_rfl (h.shape.q i).1).chain ?_)
  rw [accumulate,zero_mul,zero_add]
  exact finish h d hi r own

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct packPolyCoeffsArt v.value := by
  refine Invocation.certify (ntt:=false) packPolyCoeffs_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun _ _ => rfl)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Pack
