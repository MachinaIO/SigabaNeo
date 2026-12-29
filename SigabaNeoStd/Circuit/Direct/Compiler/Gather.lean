import SigabaNeoStd.Circuit.Direct.Compiler.Store

/-! The standard gather is an ordinary two-port logic phase. The entire
table is read by public wiring before the secret address reaches the block. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block Ops
set_option autoImplicit false
variable {g : Implementation} {κ ops : Nat} {e : WiringEnv} {s : Store} {R : Locks}

def tableBus (d n w : Nat) (index data : List Nat) : Bus :=
  portIn 1 d index (portIn n w data (fun _ => false))

theorem table_addr (d n w k : Nat) (data : List Nat) (i : Nat) (hi : i < d) :
    tableBus d n w [k] data i = k.testBit i := by
  simpa [tableBus] using portIn_at [k] (portIn n w data (fun _ => false))
    (by decide : 0 < 1) hi

theorem table_value {d w k : Nat} {a : Array Nat} (hk : k < 2^d) (ha : k < a.size)
    (hf : Fits w a.toList) :
    bits w ((Direct.gather a.size w d).data.run (tableBus d a.size w [k] a.toList)) = a[k] := by
  have hx : a[k] ∈ a.toList := by simp
  apply bits_nat (hf _ hx)
  intro i hi
  rw [gather_data w _ hk (table_addr _ _ _ _ _) ha i hi]
  unfold tableBus portIn
  rw [Nat.one_mul,append_right,append_left (word_index ha hi),values_at _ _ hi]
  simp [List.getD,ha]

theorem lookup_run (dst : Ref) (buf : String) (idx : Ref) (n w d out : Nat) :
    Phase.run g κ (Program.handler (ops := ops)) s (Template.lookup e dst buf idx n w d out) =
      (do
        let v ← readRef κ s e idx 1
        let a ← readRef κ s e {buf} n
        let x := tableBus d n w v a
        guardM ((gatherTo n w d out).valid.all fun b => b.run x 0)
        storeWires κ s e dst [bits out ((gatherTo n w d out).data.run x)]) := by
  simp only [Template.lookup,Phase.run,List.length_cons,List.length_nil,and_self,
    decide_true,guardM,↓reduceIte,pure_bind,List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,
    List.mapM_nil,bind_assoc,freshBits,Size.eval,outputs,List.range_one,List.map_cons,
    List.map_nil,List.foldlM_cons,List.foldlM_nil,bind_pure,Nat.zero_mul,Nat.zero_add]
  rfl

private theorem overflow (dst : Ref) {a : Nat} (h : ¬ a < 2^widthAt g κ e dst) :
    writeRef (m := Exec ops) g κ s e dst [a] = failure := by
  simp only [writeRef,Store.get]
  cases s.lookup dst.buf with
  | none => exact failure_bind _
  | some buf =>
    rw [pure_bind]
    cases hb : g.buffer? dst.buf with
    | none => rfl
    | some b =>
      simp only [widthAt,hb,Option.map_some,Option.getD_some] at h
      simp only [List.all_cons,List.all_nil,decide_eq_false h,Bool.false_and,guardM]
      split <;> simp

theorem gather_ok (hs : Bounded g κ e R s) (dst : Ref) (buf : String) (idx : Ref)
    (free : ∀ v, R dst.buf v) :
    Related (ops := ops) (Bounded g κ e R)
      (Phase.run g κ Program.handler s (Template.lookup e dst buf idx (tableLength g κ buf)
        ((width g {buf}).eval κ e) ((width g idx).eval κ e) ((width g dst).eval κ e)))
      ((Node.gather dst buf idx).run g κ Program.handler e s) := by
  rw [lookup_run,Node.run,width_eq g κ e idx,width_eq g κ e dst]
  refine (read_ok hs idx 1).bind (fun v hv => ?_)
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp hv.1
  have hk := hv.2 k List.mem_cons_self
  simp only [readRef,Store.get]
  cases ha : s.lookup buf with
  | none => simp only [failure_bind]; exact .fail
  | some a =>
    obtain ⟨b,hb,hl,hf⟩ := hs.typed _ _ ha
    have hn : tableLength g κ buf = a.size := by simp [tableLength,hb,hl]
    have hwidth : (width g {buf}).eval κ e = b.width.eval κ e := by simp [width,hb]
    have rows := read_array_zero a a.size (by simp)
    rw [List.take_of_length_le (by simp)] at rows
    simp only [hn,hwidth,pure_bind,show Index.eval κ e {} = 0 from rfl,guardM,Nat.zero_add,
      le_refl,decide_true,↓reduceIte,rows,List.headD]
    rw [gatherTo_valid,gather_valid _ _ _ hk (table_addr _ _ _ _ _)]
    by_cases hi : k < a.size
    · have get := table_value hk hi hf
      rw [Array.getElem?_eq_getElem hi,decide_eq_true hi,Bool.true_and,get]
      by_cases fit : a[k] < 2^widthAt g κ e dst
      · have h := gatherTo_data a.size (b.width.eval κ e) (widthAt g κ e idx)
          (widthAt g κ e dst) (tableBus (widthAt g κ e idx) a.size (b.width.eval κ e) [k] a.toList)
          (by rw [get]; exact fit)
        rw [decide_eq_true fit,ite_eq_left rfl,pure_bind,h,get]
        exact write_ok hs dst free (by simpa [Fits] using fit)
      · simp only [decide_eq_false fit,Bool.false_eq_true,↓reduceIte,failure_bind,overflow dst fit]
        exact .fail
    · rw [Array.getElem?_eq_none (by omega),decide_eq_false hi,Bool.false_and,
        ite_eq_right (by decide),failure_bind]
      exact .fail

end SigabaNeo.Circuit.Direct.Compiler
