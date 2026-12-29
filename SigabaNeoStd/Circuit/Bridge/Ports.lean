import SigabaNeoStd.Circuit.Bridge.Logic

/-! Static views for the typed interface. Zero-bit inputs and outputs need no data pins. -/
namespace SigabaNeo.Fixed.Simulation
open SigabaNeo.Circuit.Direct Block
set_option autoImplicit false
set_option maxHeartbeats 600000


variable {Γ Δ Ψ : List Ty} {w : Width} {n : Nat}

def total (Γ : List Ty) := (Γ.map Ty.width).sum

@[simp] theorem total_nil : total [] = 0 := rfl

@[simp] theorem total_cons (t : Ty) (Γ : List Ty) : total (t::Γ) = t.width + total Γ := by
  simp [total]

def width (t : Ty) : Width := ⟨t.width,by cases t <;> first | exact Nat.zero_lt_one | exact Width.pos _⟩

theorem stream_word (v : BitVec n) (i : Nat) (hi : i<n) :
    stream (word v) i = v.getLsbD i := by
  simp [stream,word,List.getD,hi,BitVec.getLsbD_eq_getElem]

def combined (w : Width) : List Ty → Width
  | [] => w
  | t::ts => (combined w ts).join (width t)

abbrev Routing (Γ Ψ : List Ty) := ∀ {t : Ty}, Ref Γ t → Ref Ψ t

def gather (base : View Ψ (.bits w)) : (Γ : List Ty) → Routing Γ Ψ → View Ψ (.bits (combined w Γ))
  | [],_ => base
  | t::ts,r => .concat (gather base ts (fun v => r (.prev v)))
      (.cast (.wire (r .here)) (u := .bits (width t)) rfl)

theorem gather_bit (base : View Ψ (.bits w)) (env : Env Ψ) (xs : Env Γ)
    (r : Routing Γ Ψ) (hr : ∀ {t} (v : Ref Γ t), env.get (r v) = xs.get v)
    (tail : List Bool)
    (ht : ∀ i < tail.length, (base.eval env).data.getLsbD i = stream tail i) :
    ∀ i < (encode xs ++ tail).length, ((gather base Γ r).eval env).data.getLsbD i =
      stream (encode xs ++ tail) i := by
  induction xs with
  | nil => exact ht
  | @cons t ts x xs ih =>
    intro i hi
    rw [encode,List.append_assoc] at hi ⊢
    change (((gather base ts (fun v => r (.prev v))).eval env).data ++
      (env.get (r (Ref.here (t:=t) (Γ:=ts)))).data).getLsbD i = _
    rw [hr,Bundle.get,stream_append,BitVec.getLsbD_append]
    have hw : (word x.data).length = t.width := by simp [word]
    rw [hw]
    by_cases hu : i<t.width
    · rw [ite_eq_left hu,append_left hu,stream_word _ _ hu]
    · rw [ite_eq_right hu]
      have hh : i-t.width < (encode xs ++ tail).length := by
        rw [List.length_append,hw] at hi;omega
      exact (ih (fun v => r (.prev v)) (fun v => hr (.prev v)) _ hh).trans
        (by simp only [append,hu,ite_false])

def outputWidth (Δ : List Ty) : Width := ⟨total Δ+1,Nat.succ_pos _⟩

def scatter (v : View Ψ (.bits w)) :
    (Δ : List Ty) → (p : Nat) → p+total Δ ≤ w.n → Bundle (View Ψ) Δ
  | [],_,_ => .nil
  | t::ts,p,h => .cons
      (.cast (.slice v p (width t) (by rw [total_cons] at h;change p+t.width≤w.n;omega)) rfl)
      (scatter v ts (p+t.width) (by rw [total_cons] at h;omega))

theorem scatter_correct (v : View Ψ (.bits w)) (env : Env Ψ) (ys : Env Δ)
    (p : Nat) (hp : p+total Δ ≤ w.n)
    (hv : ∀ i < total Δ, (v.eval env).data.getLsbD (p+i) = stream (encode ys) i) :
    (scatter v Δ p hp).map (fun _ u => u.eval env) = ys := by
  induction ys generalizing p with
  | nil => rfl
  | @cons t ts y ys ih =>
    have hw : (word y.data).length = t.width := by simp [word]
    simp only [encode,stream_append,hw,total_cons] at hv
    rw [scatter,Bundle.map]
    congr 1
    · apply congrArg Val.mk
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      change ((v.eval env).data.extractLsb' p t.width).getLsbD i = _
      rw [BitVec.getLsbD_extractLsb',decide_eq_true hi,Bool.true_and,hv i (by omega),
        append_left hi,stream_word _ _ hi]
    · apply ih
      intro i hi
      rw [Nat.add_assoc,hv _ (by omega),append_right]
end SigabaNeo.Fixed.Simulation
