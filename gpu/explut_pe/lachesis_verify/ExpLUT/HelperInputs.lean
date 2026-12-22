import ExpLUT.HelperPrivate

/-! Argument slicing and global reads use the actual launch and sparse heap.
The required inputs are residues, powers and Shoup precomputations, described
by their byte addresses. No instruction trace is supplied by the caller. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Helper

def Lane.Fits (p : Lane) := p.ring < B ∧ p.src < B ∧ p.product < B ∧ p.dst < B ∧ p.count < 2^31

def Lane.packed (p : Lane) := p.ring + B*(p.src + B*(p.product + B*(p.dst+B*p.online.toNat)))

def argName (L : Nat) :=
  if L = 4 then "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peHelperEEEvT_i"
  else "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peHelperEEEvT_i"

private theorem packedByte {p : Lane} {k v : Nat} (h : p.packed / 2^(8*k) % B = v)
    (j : Nat) (hj : j < 8) : bits p.packed (8*(k+j)) 8 = (byteOf v j).val := by
  change p.packed / 2^(8*(k+j)) % 2^8 = v / 2^(8*j) % 2^8
  rw [Nat.mul_add,pow_add,← Nat.div_div_eq_div_mul,← h,
    ← Nat.mod_mul_right_div_self _ (2^(8*j)) (2^8),← Nat.mod_mul_right_div_self (_ % B) (2^(8*j)) (2^8)]
  rw [Nat.mod_mod_of_dvd _ (show 2^(8*j)*2^8 ∣ B by
    rw [← pow_add]
    exact pow_dvd_pow 2 (by omega : 8*j+8 ≤ 64))]

private theorem param {p : Lane} {h : Heap} {m : Bytes} {v a k off : Nat}
    (name : String) (fresh : Fresh m) (bound : v < 2^(8*k))
    (loc : (p.env h).elems (.sp .param) k 1 a =
      some [(List.range k).map (fun j => Loc.byte name none (off+j))])
    (init : ∀ j < k, p.init h (.byte name none (off+j)) = Val.num (byteOf v j).val) :
    Runs p h m [.read (.sp .param) k a v] m := by
  let ls := (List.range k).map (fun j => Loc.byte name none (off+j))
  have read : readLE (p.init h) m ls = some v := by
    apply replay_read_bytes bound
    unfold ls
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp [getByte,fresh name (off+j),init j (List.mem_range.mp hj),(byteOf v j).isLt]
  have allow : ls.all (Dense.checkLoad h 32 p.i (p.read h)) = true := by
    simp [ls,List.all_eq_true,Dense.checkLoad]
  refine Runs.one ⟨bound,_,loc⟩ ?_
  change (p.env h).elems _ _ _ _ = some [ls] at loc
  simp [Checked.commit,Lane.accept,Access.record,locations,loc,Dense.checkEvent,allow,publish,event,read]

end Helper
open Helper

theorem helper_args {p : Lane} {h : Heap} {m : Bytes} (shape : p.L = 4 ∨ p.L = 7)
    (fit : p.Fits) (fresh : Fresh m) :
    Runs p h m p.args m ∧ Runs p h m [.read (.sp .param) 8 262168 p.dst] m := by
  obtain ⟨hr,hs,hp,hd,hn⟩ := fit
  have fix (k a : Nat) : (p.env h).elems (.sp .param) k 1 a =
      ((scalarLaunch ⟨0,1,by decide⟩ (fun _ => none) []).env (kernel p.L) 0 0).elems
        (.sp .param) k 1 a := by
    unfold Env.elems
    rfl
  have slice (k v n : Nat) (len : n ≤ 8) (eq : p.packed / 2^(8*k) % B = v) :
      ∀ j < n, p.init h (.byte (argName p.L ++ "_param_0") none (k+j)) =
        Val.num (byteOf v j).val := by
    intro j hj
    rw [Lane.init,Batch.init,Lane.batch]
    rcases shape with hl|hl <;> rw [hl] <;> exact congrArg Val.num (packedByte eq j (by omega))
  have n : Runs p h m [.read (.sp .param) 4 524288 p.count] m := by
    refine param (off := 0) (argName p.L ++ "_param_1") fresh (by omega) ?_ ?_
    · rw [fix]; rcases shape with hl|hl <;> rw [hl] <;> decide +kernel
    · intro j _
      rw [Nat.zero_add,Lane.init,Batch.init,Lane.batch]
      rcases shape with hl|hl <;> rw [hl] <;> rfl
  have s : Runs p h m [.read (.sp .param) 8 262152 p.src] m := by
    refine param (off := 8) (argName p.L ++ "_param_0") fresh hs (by rw [fix]; rcases shape with hl|hl <;> rw [hl] <;> decide +kernel)
      (slice 8 _ _ (by decide) ?_)
    unfold Lane.packed
    unfold B at *
    omega
  have r : Runs p h m [.read (.sp .param) 8 262144 p.ring] m := by
    refine param (off := 0) (argName p.L ++ "_param_0") fresh hr (by rw [fix]; rcases shape with hl|hl <;> rw [hl] <;> decide +kernel)
      (slice 0 _ _ (by decide) ?_)
    unfold Lane.packed
    unfold B at *
    omega
  have prod : Runs p h m [.read (.sp .param) 8 262160 p.product] m := by
    refine param (off := 16) (argName p.L ++ "_param_0") fresh hp (by rw [fix]; rcases shape with hl|hl <;> rw [hl] <;> decide +kernel)
      (slice 16 _ _ (by decide) ?_)
    unfold Lane.packed
    unfold B at *
    omega
  refine ⟨n.append (prod.append (s.append r)),param (off := 24) (argName p.L ++ "_param_0")
    fresh hd (by rw [fix]; rcases shape with hl|hl <;> rw [hl] <;> decide +kernel) (slice 24 _ _ (by decide) ?_)⟩
  unfold Lane.packed
  unfold B at *
  omega

#print axioms helper_args
end ExpLUT
