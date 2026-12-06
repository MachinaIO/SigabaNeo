import PE.Impl.ExpLUT.Asymptotic.ScaledRegisters

/-! The loop certificate preserves constant trip counts for multiplicative recurrences. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
open AdvancedEncryption.ExpLUT.Prog.RedKeyC4

private theorem join_entry {b} (hb : 0 < b) (E : List ℕ) (p q : C4E) (x : Fin 64 → ℕ)
    (hx : x ≤ bx (box b E)) :
    (entry b p).ev x ≤ (entry b (p.join E q)).ev x ∧
    (entry b q).ev x ≤ (entry b (p.join E q)).ev x := by
  have hv := ev_bound hb q (fun r => (hx r).trans_eq (bx_box ..))
  rw [← C4E.evL_eq] at hv
  rcases p with ⟨a,_ | ⟨i,m,d⟩⟩ <;> rcases q with ⟨z,_ | ⟨j,u,v⟩⟩
  all_goals simp only [C4E.join] at *
  all_goals try split_ifs with he
  all_goals try subst j
  all_goals simp only [entry,C4E.ev,Option.map_none,Option.map_some,max_eq hb,max_mul_of_nonneg _ _ (Nat.zero_le _)] at *
  all_goals first | omega | constructor <;> omega

theorem join_bound {b} (hb : 0 < b) (E : List ℕ) (p q : C4T) (x : Fin 64 → ℕ)
    (hx : x ≤ bx (box b E)) :
    tAp (transform b p) x ≤ tAp (transform b (tjoin E p q)) x ∧
    tAp (transform b q) x ≤ tAp (transform b (tjoin E p q)) x := by
  have aux (r : Fin 64) := join_entry hb E (tget p r.val) (tget q r.val) x hx
  constructor <;> intro r <;> simp only [tAp,get_transform,tjoin,tget_tmk,kmem_kunion]
  all_goals split_ifs with h
  all_goals first | exact (aux r).1 | exact (aux r).2 | skip
  all_goals simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at h
  all_goals first | rw [tget_not_key _ _ h.1] | rw [tget_not_key _ _ h.2]

private theorem get_loop (t : C4T) (B : List ℕ) (R k : ℕ) :
    tget (tloop t B R) k = (tget t k).loop k B R := by
  simp only [tloop,tget_tmk]; split_ifs with h
  · rfl
  · rw [tget_not_key _ _ (by simpa only [Bool.not_eq_true] using h)]
    simp [c4Id,C4E.loop,pw]

private theorem power_bound {b} (hb : 0 < b) (m R : ℕ) (h : R ≤ 64 ∨ m ≤ 1) :
    pw (max (lift b m) 1) (lift b R) ≤ lift b (pw (max m 1) R) := by
  simp only [pw_eq]
  rcases h with h | h
  · rw [small _ h, ← one b, ← max_eq hb, one]
    exact pow_le hb _ _
  · rw [small _ (by omega : m ≤ 64),max_eq_right h,one_pow,one_pow,one]

theorem loop_bound {b} (hb : 0 < b) (t : C4T) (E : List ℕ) (R : ℕ)
    (ok : loopOK t R = true) (x : Fin 64 → ℕ) :
    tAp (tloop (transform b t) (box b E) (lift b R)) x ≤
      tAp (transform b (tloop t E R)) x := by
  intro r
  rw [tAp_tloop]
  simp only [tAp,get_transform,get_loop]
  generalize he : tget t r.val = e
  rcases e with ⟨a,_ | ⟨s,m,d⟩⟩
  · simp [entry,C4E.loop,C4E.ev]
  · by_cases hr : s = r.val
    · subst s
      have cond : R ≤ 64 ∨ m ≤ 1 := by
        simp only [loopOK,Bool.or_eq_true,Nat.ble_eq] at ok
        rcases ok with h | h
        · exact Or.inl h
        · right
          by_cases hk : kmem (keys t) r.val
          · have hv := List.all_eq_true.mp h r.val ((kmem_iff ..).mp hk)
            simpa [he] using hv
          · rw [tget_not_key t r.val (by simpa only [Bool.not_eq_true] using hk)] at he
            cases he; decide
      let p := pw (max m 1) R
      have hp : pw (max (lift b m) 1) (lift b R) ≤ lift b p := power_bound hb m R cond
      have hd := mul hb R d
      have hA := (Nat.add_le_add_left hd _).trans (add hb a (R*d))
      have h1 := (Nat.mul_le_mul hp hA).trans (mul hb p (a+R*d))
      have h2 := (Nat.mul_le_mul hp hd).trans (mul hb p (R*d))
      simp only [entry,Option.map_some,C4E.loop,ite_true,C4E.ev]
      exact max_le_max h1 (Nat.add_le_add (Nat.mul_le_mul_right _ hp) h2)
    · have hu := (Nat.add_le_add_right (mul hb m (lget E s)) _).trans (add hb _ d)
      simp only [entry,Option.map_some,C4E.loop,hr,ite_false,C4E.ev,lget_box,max_eq hb,one,zero]
      exact max_le_max (max_le_max le_rfl hu) le_rfl

end AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
