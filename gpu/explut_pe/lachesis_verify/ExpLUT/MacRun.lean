import ExpLUT.MacSchedule

/-! Proof of the scheduled instructions by induction over the register book.
The body leaves all lower registers unchanged for the surrounding loops. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Mac
open Switch (Tower width exponent Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


private theorem one {s : S} {r : Row} {p : Addr} {d L : Nat} {g : Node}
    (good : r.Good) (ok : g.valid)
    (haveRegs : Known p r s (g.needs L)) (below : Before d (g.needs L)) :
    Gives s d (g.body L d) (g.events L p r) (fun u => Known p r u (g.writes d)) := by
  intro e cut tail rest cont
  have bounds := switch_bounds good.left
  cases g <;> simp [Known,Before,Node.needs,factors,baseKey,qKey,Wire.value] at haveRegs below
  case addr b n =>
    obtain ⟨j,base⟩ := haveRegs
    obtain ⟨_,lo⟩ := below
    simp only [Node.body,List.cons_append,List.nil_append]
    iterate 2 lowerALU
    refine cont _ rfl ?_ ?_
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp [Known,Node.writes,Wire.value,nextReg,atReg]
      cases b <;> simp [Node.valid] at ok <;> subst n <;> rfl
  case prior =>
    obtain ⟨b,z⟩ := haveRegs
    simp only [Node.body,List.cons_append,List.nil_append]
    lowerALU
    refine cont _ rfl ?_ ?_
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp [Known,Node.writes,Wire.value,nextReg,atReg]; rfl
  case read f =>
    refine Cert.load ?_ (cont _ rfl ?_ ?_)
    · simp [TState.val,haveRegs,address]
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp [Known,Node.writes,Wire.value,nextReg,atReg]
  case low i y =>
    obtain ⟨a,b⟩ := haveRegs
    simp only [Node.body,List.cons_append,List.nil_append]
    lowerALU
    refine cont _ rfl ?_ ?_
    · intro z hz; simp (disch := omega) only [nextReg,peek]
    · simp [Known,Node.writes,Wire.value,nextReg,atReg]; rfl
  case twist right i x w =>
    obtain ⟨hx,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,bq,bw,bu⟩ := below
    refine Switch.mulBlock bx bw bu bq hx hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    apply value.trans
    have eq : Field.value r (if right then .digit i else .src i) = (r.side right).x i := by
      cases right <;> rfl
    obtain ⟨t,q,wt,pre⟩ := mac_side good right
    change some (shoup _ (r.a.weight i) (r.a.pre i) r.a.q) = some ((r.side right).twist i)
    rw [eq,← q,← wt,← pre,Tower.pre,shoup_eq (t.2.2.2.2 i (of_decide_eq_true ok))
      ((switch_bounds t).1 i).1 t.2.1]
    rfl
  case fwd right lev i x y w =>
    obtain ⟨hx,hy,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,by',bq,bw,bu⟩ := below
    obtain ⟨t,q,wt,pre⟩ := mac_side good right
    have eq := switch_butterfly t false lev i (of_decide_eq_true ok)
    simp only [Bool.false_eq_true,ite_false,q,wt,pre] at eq
    refine Switch.fwdBlock bx by' bw bu bq hx hy hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    simp [Known,Node.writes]
    exact ⟨value.1.trans (congrArg some (congrArg Prod.fst eq)),
      value.2.trans (congrArg some (congrArg Prod.snd eq))⟩
  case factor i z y =>
    obtain ⟨hz,hv,hy,hq⟩ := haveRegs
    obtain ⟨bz,bv,by',bq⟩ := below
    refine factorBlock bz bv by' bq hz hv hy hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact value
  case mul i x y v =>
    obtain ⟨hx,hy,hv,hq⟩ := haveRegs
    obtain ⟨bx,by',bv,bq⟩ := below
    refine productBlock bx by' bv bq hx hy hv hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact value.trans (congrArg some (mac_dynamic good i))
  case rev lev i x y w =>
    obtain ⟨hx,hy,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,by',bq,bw,bu⟩ := below
    have eq := mac_inverse good lev i (of_decide_eq_true ok)
    refine Switch.revBlock bx by' bw bu bq hx hy hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    simp [Known,Node.writes]
    exact ⟨value.1.trans (congrArg some (congrArg Prod.fst eq)),
      value.2.trans (congrArg some (congrArg Prod.snd eq))⟩
  case scale i x =>
    obtain ⟨hx,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,bq,bw,bu⟩ := below
    refine Switch.mulBlock bx bw bu bq hx hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact value.trans (congrArg some (shoup_eq (mac_inv_lt good 4 i) good.left.2.2.1 good.left.2.1))
  case finish i x w =>
    obtain ⟨hx,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,bq,bw,bu⟩ := below
    refine Switch.mulBlock bx bw bu bq hx hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    have small : r.scale i < r.a.q := Nat.mod_lt _ good.left.1
    exact value.trans (congrArg some (shoup_eq small (bounds.1 ((32-i)%32)).1 good.left.2.1))
  case sum i x a =>
    obtain ⟨hx,ha,hq⟩ := haveRegs
    obtain ⟨bx,ba,bq⟩ := below
    refine sumBlock bx ba bq hx ha hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    have small : r.term i < r.a.q := Nat.mod_lt _ good.left.1
    have eq := sum_eq small (good.sum i (of_decide_eq_true ok)) good.left.2.1
    rw [Nat.add_comm] at eq
    exact value.trans (congrArg some eq)
  case save i x =>
    obtain ⟨dst,val⟩ := haveRegs
    have small : r.out i % B = r.out i :=
      Nat.mod_eq_of_lt ((show r.out i < r.a.q from Nat.mod_lt _ good.left.1).trans
        (by have := good.left.2.1; omega))
    simp only [Node.events,List.cons_append,List.nil_append]
    rw [← small]
    refine Cert.localWord _ ?_ val (cont _ rfl (fun _ _ => rfl) ?_)
    · simp [TState.val,dst,address,Addr.atBase]
    · simp [Known,Node.writes]

private theorem chain {s : S} {p : Addr} {r : Row} {L d : Nat} {gs : List Node}
    {bk : Book} (good : r.Good) (low : first L ≤ d)
    (known : Known p r s bk) (bound : Before d bk)
    (ok : validate L d bk gs = true) :
    Gives s (first L) (body L d gs) (events L p r gs) (fun _ => True) := by
  induction gs generalizing s d bk with
  | nil =>
    intro e cut tail rest cont
    exact cont s rfl (fun _ _ => rfl) trivial
  | cons g gs ih =>
    simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨valid,needs⟩,writes⟩,ok⟩ := ok
    intro e cut tail rest cont
    rw [body,List.append_assoc,events,List.flatMap_cons,List.append_assoc]
    refine one good valid (fun z hz => known z (needs z hz))
      (fun z hz => bound z (needs z hz)) ?_
    intro u pc keep vals
    have next : Known p r u (g.writes d ++ bk) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact vals z hz
      · rw [keep _ (bound z hz),known z hz]
    have nextB : Before (d+g.count) (g.writes d ++ bk) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact writes z hz
      · exact Nat.lt_add_right _ (bound z hz)
    refine ih (by omega) next nextB ok ?_
    intro v pc' keep' final
    refine cont _ ?_ (fun i hi => (keep' i hi).trans (keep i (by omega))) final
    rw [body,List.length_append,pc',pc,Nat.add_assoc]

end Mac
open Mac

theorem mac_tower {L : Nat} {p : Addr} {r : Row} {s : S}
    (shape : L = 4 ∨ L = 7) (good : r.Good) (regs : Known p r s (initial L)) :
    Switch.Gives s (first L) (Mac.code L) (Mac.trace L p r) (fun _ => True) := by
  obtain ⟨ok,low,_⟩ := mac_schedule shape
  exact Mac.chain good le_rfl regs low ok

#print axioms mac_tower
end ExpLUT
