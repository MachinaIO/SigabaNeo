import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillValue
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWord

/-!
# The leader adds the signed block reduction and all lanes advance
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open PtxSym.Block.Straight
variable {σ : Shape} {base width : ℕ} {T : Type} {P : Machine T} {t : T} {s : Thread} {M N : Mem}
    {R : WriteSet}
  {a : UInt64} {i j x c : ℕ} {v : ℕ → ℤ}

variable {y : ℤ}

theorem recover {s : Thread} {ρ : SymRegs} {pc : ℕ}
    (safe : s.fault = false) (loc : s.pc = pc)
    (h : Known s 0 (ρ.map fun p => (p.1,p.2.toNat))) : Abs s pc ρ := by
  refine ⟨safe,loc,?_⟩
  intro r v eq
  induction ρ with
  | nil => cases eq
  | cons p ρ ih =>
    obtain ⟨d,z⟩ := p
    rw [List.map_cons,Known,Nat.zero_add] at h
    rw [look] at eq
    cases hd : Nat.beq d r <;> rw [hd] at eq
    · exact ih h.2 eq
    · have he : d = r := Nat.eq_of_beq_eq_true hd
      have hv : z = v := Option.some.inj eq
      exact he ▸ hv ▸ h.1

def update (x : ℕ) (y : ℤ) (j : ℕ) := (Accumulator.addTerm x y (24*j)).toNat

theorem leader (hc : (P.env t).code = (σ.kernel base width).body)
    (hj : j < 11) (hy : |y| < 2^127)
    (h : Abs s (σ.pc 233) (liveAt (result (.refill σ)) y (frame a j x) 0)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 521) (list (frame a j (update x y j)) 0) := by
  shapes σ <;>
  · have read := h.2.2
    have old (k : ℕ) (hk : k < 11) : s.regs (22-k) = some (Fixed.word x k) := by
      rw [← DecisionFirst.word_nat x k]
      apply read
      interval_cases k <;> rfl
    have known : Known s 0 (Term.input σ x y j) := by
      refine ⟨(read (σ.reg 159) (u (lo y)) rfl).trans (congrArg some (word_lo _)),
        (read (σ.reg 160) (u (hi y)) rfl).trans (congrArg some (word_hi _)),
        (read 11 (u j) rfl).trans (congrArg some (toNat_ofNat_lt (by omega))),
        old 0 (by decide),
        old 1 (by decide),
        old 2 (by decide),
        old 3 (by decide),
        old 4 (by decide),
        old 5 (by decide),
        old 6 (by decide),
        old 7 (by decide),
        old 8 (by decide),
        old 9 (by decide),
        old 10 (by decide),trivial⟩
    obtain ⟨z,path,safe,loc,f,keep⟩ :=
      (Term.all σ base width x y j hj).run (R := R) (M := M) (N := N)
      hc h.1 h.2.1 known
    refine ⟨z,path,recover safe loc ?_⟩
    have same (r : ℕ) (v : UInt64) (hp : Term.writes r = false)
        (hr : look (liveAt (result (.refill σ)) y (frame a j x) 0) r = some v) :
        z.regs r = some v.toNat := (keep r hp).trans (read r v hr)
    have written (k : ℕ) (hk : k < 11) :
        z.regs (22-k) = some (u (Fixed.word (update x y j) k)).toNat := by
      rw [DecisionFirst.word_nat,update,← Term.word_eq hy _ _ hk]
      have a := f.tracks
      have pos : find (Term.output x y j) (22-k) = some (Term.result x y (24*j) k) := by
        interval_cases k <;> rfl
      simpa using a _ _ pos
    exact ⟨same 9 _ rfl rfl,
      same 10 _ rfl rfl,
      same 11 _ rfl rfl,
      same 3 _ rfl rfl,
      same 4 _ rfl rfl,
      same 5 _ rfl rfl,
      same 6 _ rfl rfl,
      same 7 _ rfl rfl,
      same 8 _ rfl rfl,
      same 24 _ rfl rfl,
      same 28 _ rfl rfl,
      same 30 _ rfl rfl,
      same 31 _ rfl rfl,
      written 0 (by decide),
      written 1 (by decide),
      written 2 (by decide),
      written 3 (by decide),
      written 4 (by decide),
      written 5 (by decide),
      written 6 (by decide),
      written 7 (by decide),
      written 8 (by decide),
      written 9 (by decide),
      written 10 (by decide),trivial⟩

theorem add (hc : (P.env t).code = (σ.kernel base width).body)
    (hj : j < 11) (hy : |y| < 2^127) {b : ℤ} (hb : i = 0 → b = y)
    (h : Abs s (σ.pc 232) (liveAt (result (.refill σ)) b (frame a j x) i)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 521) (list (frame a j (update x y j)) i) := by
  shapes σ <;>
  · by_cases hz : i = 0
    · subst i
      rw [hb rfl] at h
      obtain ⟨u,p,hu⟩ := fall (R := R) (M := M) (N := N) (p := 10) (dest := σ.pc 521)
        h hc rfl rfl
      obtain ⟨z,q,hn⟩ := leader (R := R) (M := M) (N := N) hc hj hy hu
      exact ⟨z,p.before q,hn⟩
    · have gate : look (liveAt (result (.refill σ)) b (frame a j x) i) 10 = some 1 := by
        change some (if i = 0 then (0:UInt64) else 1) = _
        rw [ite_eq_right hz]
      obtain ⟨z,p,hz'⟩ := taken (R := R) (M := M) (N := N) (p := 10) (dest := σ.pc 521)
        (v := 1) h hc rfl gate (by decide)
      have he : list (frame a j (update x y j)) i = list (frame a j x) i := by
        simp [list,frame,accumulator,hz,Function.comp_def]
      rw [he]
      exact ⟨z,p,hz'.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

theorem advancePlane (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (hj : j < 11) (h : Abs s (σ.pc 521) (list (frame a j x) i)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (if j+1 < 11 then 43 else σ.pc 524) (list (frame a (j+1) x) i) := by
  shapes σ <;>
  · have next : low32 (u j+1) = u (j+1) := by
      change low32 (u j + u 1) = _
      rw [← UInt64.ofNat_add,low32,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    have flag : (if (low32 (u j+1)).toNat % 2^32 = 11 then (0:UInt64) else 1) =
        if j+1 < 11 then 1 else 0 := by
      rw [next,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> first | rfl | omega
    obtain ⟨u,p,hu⟩ := straight (R := R) (M := M) (N := N) h hc hw 2 []
      ((σ.reg 491,if j+1 < 11 then 1 else 0)::list (frame a (j+1) x) i) rfl
      ⟨congrArg some flag,rfl,rfl,congrArg some next,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    by_cases more : j+1 < 11
    · rw [ite_eq_left more] at hu ⊢
      obtain ⟨z,q,hz⟩ := taken (R := R) (M := M) (N := N) (p := σ.reg 491) (dest := 43)
        (v := 1) hu hc rfl rfl (by decide)
      exact ⟨z,p.before q,hz.tail rfl⟩
    · rw [ite_eq_right more] at hu ⊢
      obtain ⟨z,q,hz⟩ := fall (R := R) (M := M) (N := N) (p := σ.reg 491) (dest := 43)
        hu hc rfl rfl
      exact ⟨z,p.before q,hz.tail rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
