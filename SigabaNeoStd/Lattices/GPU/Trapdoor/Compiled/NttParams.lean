import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttDevice
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch

/-!
# Parameter loads of the admitted NTT launch

The first argument is the 2048-byte packed `RawNttBatch`. The remaining
arguments are scalars fixed by the launch.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def argName (f : Bool) (i : ℕ) : String :=
  "_ZN6sigaba4mp1222raw_ntt_blocked_kernelILb" ++ (if f then "1" else "0") ++
    "ELj4EjNS0_18RawNttMatrixSourceEEEvNS0_11RawNttBatchEmjjmT2__param_" ++ toString i

theorem param_vars (f : Bool) :
    ((kernel f).vars 8192).vars.filter (·.space == .param) =
      [⟨argName f 0,.param,262144,2048,8,[]⟩,⟨argName f 1,.param,524288,8,8,[]⟩,
       ⟨argName f 2,.param,786432,4,4,[]⟩,⟨argName f 3,.param,1048576,4,4,[]⟩,
       ⟨argName f 4,.param,1310720,8,8,[]⟩,⟨argName f 5,.param,1572864,8,8,[]⟩] := by
  cases f <;> rfl

theorem param_find (polys count packed : ℕ) (heap : List Alloc) (f : Bool) {i : ℕ} (hi : i < 6) :
    (((kernel f).params.zip (launch polys count packed heap).args).find?
      (·.1.name == argName f i)).map Prod.snd = [packed,1,1024,1024,0,0][i]? := by
  cases f <;> interval_cases i <;> rfl

/-- A slice of a little-endian value agrees with it on every byte. -/
theorem slice_byte {x b w j : ℕ} (hj : j < w) :
    bits x (8*(b+j)) 8 = bits (bits x (8*b) (8*w)) (8*j) 8 := by
  unfold bits
  rw [show 8*w = 8*j + (8*(w-j-1)+8) by omega,pow_add,Nat.mod_mul_right_div_self,
    pow_add (2:ℕ) (8*(w-j-1)) 8,Nat.mod_mul_left_mod,Nat.div_div_eq_div_mul,← pow_add,
    Nat.mul_add]

/-- An argument byte range read through a write set that admits every argument byte. -/
theorem argument {ℓ : KLaunch} {d : KDecoded} {R : WriteSet} {name : String}
    {c t base value w i v : ℕ} (hw : 0 < w) (ro : ∀ n j, R (.byte n none j))
    (find : ((d.params.zip ℓ.args).find? (·.1.name == name)).map Prod.snd = some value)
    (loc : ∀ j al, j < w → (al = w ∧ j = 0) ∨ al = 1 →
      (d.vars ℓ.dyn).locate c t .param al (base+i+j) = some (.byte name none (i+j)))
    (hv : v < 2^(8*w)) (val : ∀ j < w, bits value (8*(i+j)) 8 = bits v (8*j) 8) :
    Load (ℓ.env d c t) R (ℓ.init d) (.sp .param) w (base+i) v := by
  obtain ⟨⟨x,y⟩,he,h⟩ := Option.map_eq_some_iff.mp find
  change y = value at h
  subst y
  refine Load.of_map (elems (f := fun j => .byte name none (i+j))
    (loc 0 w hw (.inl ⟨rfl,rfl⟩)) (fun j hj => loc j 1 hj (.inr rfl)))
    (fun _ _ => ro _ _) hv (fun j hj => ?_)
  simp [KLaunch.init,Loc.init,he,val j hj]

variable {polys count packed : ℕ} {heap : List Alloc} {R : WriteSet}

/-- A four- or eight-byte field of the packed batch argument. -/
theorem packed_load (ro : ∀ n j, R (.byte n none j)) (f : Bool) (t : Id polys count)
    {b w v : ℕ} (hw : w = 4 ∨ w = 8) (al : b % w = 0) (hb : b+w ≤ 2048)
    (hv : bits packed (8*b) (8*w) = v) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) R
      ((launch polys count packed heap).init (kernel f)) (.sp .param) w (262144+b) v := by
  subst hv
  refine argument (ℓ := launch polys count packed heap) (d := kernel f) (name := argName f 0)
    (c := t.1.val) (t := t.2.val) (by omega) ro (param_find polys count packed heap f (i := 0) (by decide))
    ?_ (Nat.mod_lt _ (by positivity)) (fun j hj => slice_byte hj)
  intro j a hj ha
  change ((kernel f).vars 8192).locate _ _ _ _ _ = _
  unfold Vars.locate
  rw [param_vars]
  have h₁ : 262144+b+j < 262144+2048 := by omega
  have h₂ : 262144+b+j-262144 = b+j := by omega
  have h₃ : 8 % a = 0 ∧ (b+j) % a = 0 := by
    rcases ha with ⟨rfl,rfl⟩|rfl
    · rcases hw with rfl|rfl <;> omega
    · omega
  simp [Nat.add_assoc] at h₁ ⊢
  simp [h₁,h₃.1,h₃.2]

theorem packed_load_args (f : Bool) (t : Id polys count) {b w v : ℕ}
    (hw : w = 4 ∨ w = 8) (al : b % w = 0) (hb : b+w ≤ 2048)
    (hv : bits packed (8*b) (8*w) = v) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) Sum.argsOnly
      ((launch polys count packed heap).init (kernel f)) (.sp .param) w (262144+b) v :=
  packed_load (fun _ _ => trivial) f t hw al hb hv

/-- A scalar argument read at its whole width. -/
theorem scalar (ro : ∀ n j, R (.byte n none j)) (f : Bool) (t : Id polys count)
    {k w v : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4)
    (hw : w = if k = 2 ∨ k = 3 then 4 else 8)
    (hv : [packed,1,1024,1024,0,0][k]? = some v) (lt : v < 2^(8*w)) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) R
      ((launch polys count packed heap).init (kernel f)) (.sp .param) w (262144*(k+1)+0) v := by
  have hk' : k < 6 := by omega
  have pos : 0 < w := by subst hw; split_ifs <;> decide
  refine argument (ℓ := launch polys count packed heap) (d := kernel f) (name := argName f k)
    (c := t.1.val) (t := t.2.val) (i := 0) pos ro
    ((param_find polys count packed heap f hk').trans hv) ?_ lt (fun j _ => by simp)
  intro j a hj ha
  change ((kernel f).vars 8192).locate _ _ _ _ _ = _
  unfold Vars.locate
  rw [param_vars]
  have ha' : w % a = 0 ∧ j % a = 0 := by
    rcases ha with ⟨rfl,rfl⟩|rfl
    · exact ⟨Nat.mod_self _,Nat.zero_mod _⟩
    · exact ⟨Nat.mod_one _,Nat.mod_one _⟩
  obtain ⟨wa,ja⟩ := ha'
  rcases hk with rfl|rfl|rfl|rfl <;> norm_num at hw <;> subst hw
  · simp [wa,ja,show ¬524288+j < 262144+2048 by omega,
      show 524288+j < 524288+8 by omega]
  · simp [wa,ja,show ¬786432+j < 262144+2048 by omega,
      show ¬786432+j < 524288+8 by omega,show 786432+j < 786432+4 by omega]
  · simp [wa,ja,show ¬1048576+j < 262144+2048 by omega,
      show ¬1048576+j < 524288+8 by omega,show ¬1048576+j < 786432+4 by omega,
      show 1048576+j < 1048576+4 by omega]
  · simp [wa,ja,show ¬1310720+j < 262144+2048 by omega,
      show ¬1310720+j < 524288+8 by omega,show ¬1310720+j < 786432+4 by omega,
      show ¬1310720+j < 1048576+4 by omega,show 1310720+j < 1310720+8 by omega]

theorem stride_load (ro : ∀ n j, R (.byte n none j)) (f : Bool) (t : Id polys count) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) R
      ((launch polys count packed heap).init (kernel f)) (.sp .param) 8 524288 1 :=
  scalar ro f t (k := 1) (by decide) rfl rfl (by decide)

theorem size_load (ro : ∀ n j, R (.byte n none j)) (f : Bool) (t : Id polys count) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) R
      ((launch polys count packed heap).init (kernel f)) (.sp .param) 4 786432 1024 :=
  scalar ro f t (k := 2) (by decide) rfl rfl (by decide)

theorem span_load (ro : ∀ n j, R (.byte n none j)) (f : Bool) (t : Id polys count) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) R
      ((launch polys count packed heap).init (kernel f)) (.sp .param) 4 1048576 1024 :=
  scalar ro f t (k := 3) (by decide) rfl rfl (by decide)

theorem origin_load (ro : ∀ n j, R (.byte n none j)) (f : Bool) (t : Id polys count) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) R
      ((launch polys count packed heap).init (kernel f)) (.sp .param) 8 1310720 0 :=
  scalar ro f t (k := 4) (by decide) rfl rfl (by decide)

theorem stride_load_args (f : Bool) (t : Id polys count) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) Sum.argsOnly
      ((launch polys count packed heap).init (kernel f)) (.sp .param) 8 524288 1 :=
  stride_load (fun _ _ => trivial) f t

theorem size_load_args (f : Bool) (t : Id polys count) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) Sum.argsOnly
      ((launch polys count packed heap).init (kernel f)) (.sp .param) 4 786432 1024 :=
  size_load (fun _ _ => trivial) f t

theorem span_load_args (f : Bool) (t : Id polys count) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) Sum.argsOnly
      ((launch polys count packed heap).init (kernel f)) (.sp .param) 4 1048576 1024 :=
  span_load (fun _ _ => trivial) f t

theorem origin_load_args (f : Bool) (t : Id polys count) :
    Load (((launch polys count packed heap).prog (kernel f)).env t) Sum.argsOnly
      ((launch polys count packed heap).init (kernel f)) (.sp .param) 8 1310720 0 :=
  origin_load (fun _ _ => trivial) f t

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
