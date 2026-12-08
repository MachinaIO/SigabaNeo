import SigabaNeoStd.Machines.Prog.AppendWCost
import PE.RingBTVW.LayerRowFiveCoins
import PE.RingBTVW.Prog.Pub3

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg RingBTVW.Prog

/-- Polynomial clock and tape bounds for a program that accepts inputs on the first
`inputs` tapes and leaves its results on the first `outputs` tapes. -/
structure RowStage {k : ℕ} (inputs outputs : ℕ) (p : ℕ → XProg k) : Prop where
  size : ∃ d, PolyCost (fun t => (p t).size) d
  run {cap : ℕ → ℕ} {e : ℕ} : PolyCost cap e → ∃ M T a b,
    PolyCost M a ∧ PolyCost T b ∧ (∀ t, cap t ≤ M t) ∧
    ∀ t, VB (p t) (zv inputs (cap t)) (T t) (zv outputs (M t))

abbrev RowBlock {k : ℕ} (j : ℕ) (p : ℕ → XProg k) := RowStage j j p

namespace RowStage

theorem seq {p q : ℕ → XProg k} (left : RowStage i j p) (right : RowStage j l q) :
    RowStage i l (fun t => (p t).seq (q t)) := by
  obtain ⟨_,hl⟩ := left.size
  obtain ⟨_,hr⟩ := right.size
  refine ⟨⟨_,hl.add hr⟩,?_⟩
  intro cap e hc
  obtain ⟨M,T,a,b,hm,ht,up,run⟩ := left.run hc
  obtain ⟨M',T',a',b',hm',ht',up',run'⟩ := right.run hm
  exact ⟨M',_,a',_,hm',ht.add ht',fun t => (up t).trans (up' t),fun t => (run t).seq (run' t)⟩

theorem widen {p : ℕ → XProg k} (stage : RowStage i j p) (up : j ≤ l) : RowStage i l p := by
  refine ⟨stage.size,?_⟩
  intro cap e hc
  obtain ⟨M,T,a,b,hm,ht,grow,run⟩ := stage.run hc
  refine ⟨M,T,a,b,hm,ht,grow,fun t => VB.mono (run t) le_rfl le_rfl ?_⟩
  intro f
  simp only [zv]
  split_ifs <;> omega

end RowStage

namespace RowBlock

theorem seq {p q : ℕ → XProg k} (left : RowBlock j p) (right : RowBlock j q) :
    RowBlock j (fun t => (p t).seq (q t)) := RowStage.seq left right

theorem embed {p : ℕ → XProg k} (ports : Fin k ↪ Fin l)
    (active : ∀ i, (ports i).val < j' ↔ i.val < j) (h : RowBlock j p) :
    RowBlock j' (fun t => frame ports (p t)) := by
  refine ⟨h.size,?_⟩
  intro cap e hc
  obtain ⟨M,T,a,b,hm,ht,up,run⟩ := h.run hc
  exact ⟨M,T,a,b,hm,ht,up,fun t => UBZ.frame ports active (run t) (up t)⟩

theorem sampler {p : ℕ → XProg 7} {B : ℕ → Bnd} {d}
    (size : PolyCost (fun t => (p t).size) d) (poly : PolynomialSampler B)
    (cert : ∀ t, ATBb (p t) (B t)) : RowBlock 7 p := by
  refine ⟨⟨_,size⟩,?_⟩
  intro cap e hc
  let input t := (zv 7 (cap t) : Fin 7 → ℕ)
  have initial : PolyCost (fun t => supB (input t)) e :=
    hc.mono fun t => Finset.sup_le fun i _ => zv_le 7 (cap t) i
  obtain ⟨⟨_,clock⟩,_,space⟩ := poly.physical cert initial
  refine ⟨_,_,_,_,hc.max space,clock,fun _ => Nat.le_max_left ..,fun t l fits => ?_⟩
  refine ⟨(p t).timeBoundT_mono fits,fun i => ?_⟩
  simp only [zv,ite_eq_left i.isLt]
  exact ((p t).lenBoundT_mono fits i).trans ((le_supB _ i).trans (Nat.le_max_right ..))

private theorem bounded {p : ℕ → XProg k} {need : ℕ → ℕ} {time : ℕ → ℕ → ℕ} {d a : ℕ}
    (size : PolyCost (fun t => (p t).size) d) (space : PolyCost need a)
    (clock : ∀ {cap : ℕ → ℕ} {e}, PolyCost cap e → ∃ b, PolyCost (fun t => time t (cap t)) b)
    (run : ∀ t M, need t ≤ M → UBZ j (p t) M (time t M) M) : RowBlock j p := by
  refine ⟨⟨_,size⟩,?_⟩
  intro cap e hc
  let M t := max (cap t) (need t)
  have hm : PolyCost M (max e a) := hc.max space
  obtain ⟨b,ht⟩ := clock hm
  exact ⟨M,_,_,b,hm,ht,fun _ => Nat.le_max_left ..,fun t =>
    VB.mono (run t _ (Nat.le_max_right ..)) (zv_mono (Nat.le_max_left ..)) le_rfl le_rfl⟩

local macro "table_bound" : tactic => `(tactic| with_reducible
  repeat' first | assumption | exact PolyCost.const _ | apply Five.counter_size | apply PolyCost.add
                | apply PolyCost.mul | apply PolyCost.pow | apply PolyCost.sub)

theorem get {o L : ℕ → ℕ} {a b} (offset : PolyCost o a) (width : PolyCost L b) :
    RowBlock 2 (fun t => getB (o t) (L t)) := by
  apply bounded (need := fun t => o t + L t) (time := fun t M => timeGetB (o t) (L t) M)
  · simp only [getB,size_seq]; table_bound
  · exact offset.add width
  · intro cap e hc; unfold timeGetB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_getB _ _ M

theorem one {N K : ℕ → ℕ} {a b} (dim : PolyCost N a) (bits : PolyCost K b) :
    RowBlock 1 (fun t => oneB (N t) (K t)) := by
  apply bounded (need := fun t => N t*K t+1) (time := fun t M => timeOneB (N t) (K t) M)
  · simp only [oneB,size_seq]; table_bound
  · exact (dim.mul bits).add (PolyCost.const 1)
  · intro cap e hc; unfold timeOneB
    exact ⟨_,by table_bound⟩
  · intro t M h; exact ub_oneB _ _ _ (by omega) (by omega)

theorem matMul {m n l N K : ℕ → ℕ} {d0 d1 d2 d3 d4}
    (hm : PolyCost m d0) (hn : PolyCost n d1) (hl : PolyCost l d2) (hN : PolyCost N d3) (hK : PolyCost K d4) :
    RowBlock 3 (fun t => mmB (m t) (n t) (l t) (N t) (K t)) := by
  apply bounded (need := fun t => sizeMmB (m t) (n t) (l t) (N t) (K t))
    (time := fun t M => timeMmB (m t) (n t) (l t) (N t) (K t) M)
  · simp only [mmB,size_seq]; table_bound
  · unfold sizeMmB; table_bound
  · intro cap e hc; unfold timeMmB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_mmB _ _ _ _ _ M

theorem addRows {L N K : ℕ → ℕ} {d0 d1 d2}
    (hL : PolyCost L d0) (hN : PolyCost N d1) (hK : PolyCost K d2) :
    RowBlock 3 (fun t => addB (L t) (N t) (K t)) := by
  apply bounded (need := fun t => sizeAddB (L t) (N t) (K t))
    (time := fun t M => timeAddB (L t) (N t) (K t) M)
  · simp only [addB,size_seq]; table_bound
  · unfold sizeAddB; table_bound
  · intro cap e hc; unfold timeAddB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_addB _ _ _ M

theorem transpose {m r s B Z : ℕ → ℕ} {d0 d1 d2 d3 d4}
    (hm : PolyCost m d0) (hr : PolyCost r d1) (hs : PolyCost s d2) (hB : PolyCost B d3) (hZ : PolyCost Z d4) :
    RowBlock 2 (fun t => trB (m t) (r t) (s t) (B t) (Z t)) := by
  apply bounded (need := fun t => sizeTrB (m t) (r t) (s t) (B t) (Z t))
    (time := fun t M => timeTrB (m t) (r t) (s t) (B t) (Z t) M)
  · simp only [trB,size_seq]; table_bound
  · unfold sizeTrB; table_bound
  · intro cap e hc; unfold timeTrB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_trB _ _ _ _ _ M

theorem selectBits {n B : ℕ → ℕ} {d0 d1}
    (hn : PolyCost n d0) (hB : PolyCost B d1) :
    RowBlock 4 (fun t => selB (n t) (B t)) := by
  apply bounded (need := fun t => sizeSelB (n t) (B t))
    (time := fun t M => timeSelB (n t) (B t) M)
  · simp only [selB,size_seq]; table_bound
  · unfold sizeSelB; table_bound
  · intro cap e hc; unfold timeSelB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_selB _ _ M

theorem join {a b c : ℕ → ℕ} {d0 d1 d2}
    (ha : PolyCost a d0) (hb : PolyCost b d1) (hc : PolyCost c d2) :
    RowBlock 4 (fun t => joinB (a t) (b t) (c t)) := by
  apply bounded (need := fun t => a t + b t + c t)
    (time := fun t M => timeJoinB (a t) (b t) (c t) M)
  · simp only [joinB,size_seq]; table_bound
  · table_bound
  · intro cap e hc; unfold timeJoinB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_joinB _ _ _ M

theorem subRows {L N K : ℕ → ℕ} {d0 d1 d2}
    (hL : PolyCost L d0) (hN : PolyCost N d1) (hK : PolyCost K d2) :
    RowBlock 3 (fun t => subB (L t) (N t) (K t)) := by
  apply bounded (need := fun t => sizeAddB (L t) (N t) (K t))
    (time := fun t M => timeSubB (L t) (N t) (K t) M)
  · simp only [subB,size_seq]; table_bound
  · unfold sizeAddB; table_bound
  · intro cap e hc; unfold timeSubB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_subB _ _ _ M

theorem gadget {L N K : ℕ → ℕ} {d0 d1 d2}
    (hL : PolyCost L d0) (hN : PolyCost N d1) (hK : PolyCost K d2) :
    RowBlock 1 (fun t => gadB (L t) (N t) (K t)) := by
  apply bounded (need := fun t => sizeGadB (L t) (N t) (K t))
    (time := fun t M => timeGadB (L t) (N t) (K t) M)
  · simp only [gadB,size_seq]; table_bound
  · unfold sizeGadB; table_bound
  · intro cap e hc; unfold timeGadB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_gadB _ _ _ M

theorem hashRows {P d N K : ℕ → ℕ} {d0 d1 d2 d3}
    (hp : PolyCost P d0) (hd : PolyCost d d1) (hN : PolyCost N d2) (hK : PolyCost K d3) :
    RowBlock 4 (fun t => hashB (P t) (d t) (N t) (K t)) := by
  apply bounded (need := fun t => sizeHashB (P t) (d t) (N t) (K t))
    (time := fun t M => timeHashB (P t) (d t) (N t) (K t) M)
  · simp only [hashB,size_seq]; table_bound
  · unfold sizeHashB; table_bound
  · intro cap e hc; unfold timeHashB
    exact ⟨_,by table_bound⟩
  · exact fun t M => ub_hashB _ _ _ _ M

theorem straight {p : ℕ → Tape.Prog k} {d} (free : ∀ t, (p t).LoopFree)
    (count : PolyCost (fun t => (p t).pcount) d) : RowBlock k (fun t => .prog (p t)) := by
  refine ⟨⟨_,Tape.Prog.polySize_of_pcount p free count⟩,?_⟩
  intro cap e input
  have space := input.add count
  have time := count.mul (((PolyCost.const 2).mul space).add (PolyCost.const 5))
  refine ⟨_,_,_,_,space,time,fun _ => Nat.le_add_right ..,fun t l h => ?_⟩
  have fit i := (h i).trans (zv_le k (cap t) i)
  refine ⟨Tape.Prog.timeBoundT_le_pcount _ (free t) l fit,fun i => ?_⟩
  simp only [zv,ite_eq_left i.isLt]
  exact Tape.Prog.lenBoundT_le_pcount _ (free t) l fit i

theorem fixed_noGrow (p : Tape.Prog k) (ng : p.NoGrow) : RowBlock k (fun _ => .prog p) := by
  refine ⟨⟨_,PolyCost.const p.size⟩,?_⟩
  intro cap e input
  have time := (PolyCost.const p.tbC).mul ((input.add (PolyCost.const 1)).pow p.tbD)
  refine ⟨cap,_,e,_,input,time,fun _ => le_rfl,fun t l h => ?_⟩
  have fit i := (h i).trans (zv_le k (cap t) i)
  have ub := Tape.Prog.ubp_global p (cap t) l fit
  refine ⟨ub.1.trans (Tape.Prog.timeBound_le p ng _),fun i => ?_⟩
  simp only [zv,ite_eq_left i.isLt]
  exact (ub.2 i).trans_eq (Tape.Prog.lenBound_eq p ng _)

theorem progSeq {p q : ℕ → Tape.Prog k} (a : RowBlock j (fun t => .prog (p t)))
    (b : RowBlock j (fun t => .prog (q t))) : RowBlock j (fun t => .prog ((p t).seq (q t))) := by
  have h := a.seq b
  exact ⟨h.size,h.run⟩

theorem copy (dst src : Fin k) (active : dst.val < j) :
    RowBlock j (fun _ => .prog (.prim (.copy dst src))) := by
  refine ⟨⟨_,PolyCost.const _⟩,?_⟩
  intro cap e input
  have time := ((PolyCost.const 2).mul (input.add (PolyCost.const 1))).add (PolyCost.const 3)
  refine ⟨cap,_,e,_,input,time,fun _ => le_rfl,fun t => ?_⟩
  apply VB.mono (VB.prim (.copy dst src) (zv_le j (cap t))) le_rfl le_rfl
  intro i
  by_cases eq : i = dst
  · subst i; simpa [Prim.lenT,zv,active] using zv_le j (cap t) src
  · simp [Prim.lenT,Function.update_of_ne eq]

/-- Clearing the internal scratch tapes allows a block to start on an unrestricted
bank. The active tapes retained by the reset may already contain the program inputs. -/
theorem after_clear [NeZero k] {p : ℕ → XProg k} {is : List (Fin k)}
    (cleared : ∀ i : Fin k, j ≤ i.val → i ∈ is) (block : RowBlock j p) :
    RowBlock k (fun t => (XProg.prog (setTapes (fun _ => []) is)).seq (p t)) := by
  obtain ⟨_,ps⟩ := block.size
  let reset := setTapes (fun _ => []) is
  have free : reset.LoopFree := setTapes_loopFree ..
  refine ⟨⟨_,(PolyCost.const reset.size).add ps⟩,?_⟩
  intro cap e input
  obtain ⟨M,T,a,b,hm,ht,up,run⟩ := block.run input
  let cnt := PolyCost.const reset.pcount
  let resetT := cnt.mul (((PolyCost.const 2).mul (input.add cnt)).add (PolyCost.const 5))
  refine ⟨M,_,a,_,hm,resetT.add ht,up,fun t l fit => ?_⟩
  have init i := (fit i).trans (zv_le k (cap t) i)
  have shape : reset.lenBoundT l ≤ zv j (cap t) := by
    intro i
    simp only [reset,setTapes_lengths,List.length_nil,zv]
    by_cases active : i.val < j
    · simp [active]; split <;> first | exact Nat.zero_le _ | exact init i
    · simp [active,cleared i (Nat.le_of_not_gt active)]
  have ans := run t _ shape
  refine ⟨Nat.add_le_add (Tape.Prog.timeBoundT_le_pcount reset free l init) ans.1,fun i => ?_⟩
  exact (ans.2 i).trans ((zv_le j _ i).trans_eq (by simp [zv]))

/-- Appending a fixed list of fields costs polynomial time even when input words
are already present on all tapes. -/
theorem appendList {o a b : Fin k} (oa : o ≠ a) (ob : o ≠ b) (ab : a ≠ b)
    (xs : List (Fin k)) (away : ∀ x ∈ xs, x ≠ a ∧ x ≠ b) :
    RowBlock k (fun _ => .prog (Tape.Prog.appL o a b xs)) := by
  induction xs with
  | nil => exact fixed_noGrow _ rfl
  | cons x xs ih =>
    apply progSeq _ (ih fun y hy => away y (List.mem_cons_of_mem x hy))
    obtain ⟨xa,xb⟩ := away x (List.mem_cons_self ..)
    refine ⟨⟨_,PolyCost.const _⟩,?_⟩
    intro cap e input
    let space := input.add input
    let time := (((PolyCost.const 4).mul input).add (PolyCost.const 6)).mul
      (((PolyCost.const 2).mul space).add (PolyCost.const 5))
    refine ⟨_,_,_,_,space,time,fun t => Nat.le_add_right ..,fun t l fit => ?_⟩
    have bound i := (fit i).trans (zv_le k (cap t) i)
    have h := Tape.Prog.appT_bounds oa ob ab xa xb l
      (fun i => (bound i).trans (Nat.le_add_right (cap t) (cap t))) (Nat.add_le_add (bound o) (bound x))
    refine ⟨h.1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound x)) _)),fun i => ?_⟩
    apply (h.2 i).trans
    simp only [zv,ite_eq_left i.isLt]
    split_ifs <;> first | exact Nat.add_le_add (bound o) (bound x) | exact Nat.zero_le _
                         | exact (bound x).trans (Nat.le_add_right ..) | exact (bound i).trans (Nat.le_add_right ..)

end RowBlock
end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
