import SigabaNeoStd.Circuit.Bridge.Ports

/-! Connect the input ports and independent coin tape to a deterministic NAND block. -/
namespace SigabaNeo.Fixed.Simulation
open SigabaNeo.Circuit.Direct Block
set_option autoImplicit false
set_option maxHeartbeats 600000


variable {Γ Δ : List Ty} {w : Width} {n : Nat}

def randomWidth : Nat → Width
  | 0 => one
  | n+1 => ⟨n+1,Nat.succ_pos _⟩

def random (Γ : List Ty) : (n : Nat) → Op Γ (.bits (randomWidth n))
  | 0 => .const ⟨0⟩
  | n+1 => .uniformBits ⟨n+1,Nat.succ_pos _⟩

theorem random_coins (Γ : List Ty) (n : Nat) : (random Γ n).coins = n := by cases n <;> rfl

theorem random_bit (ρ : Env Γ) (n : Nat) {d : Nat} (r : BitVec d) (h : d=n) (i : Nat) (hi : i<n) :
    ((random Γ n).eval ρ (r.extractLsb' 0 (random Γ n).coins)).data.getLsbD i =
      stream (word (r.cast h)) i := by
  rw [stream_word _ i hi,BitVec.getLsbD_cast]
  cases n with
  | zero => omega
  | succ n =>
    change (r.extractLsb' 0 (n+1)).getLsbD i = _
    simp [hi]

def source (Γ : List Ty) (w : Width) : View (.bits w :: Γ) (.bits (combined w Γ)) :=
  gather (.wire .here) Γ (fun r => .prev r)

def pureCircuit (Γ Δ : List Ty) (w : Width) (b : Block) : Circuit (.bits w :: Γ) Δ :=
  .bind (t:=.bits (outputWidth Δ))
    (.circuit (.word (source Γ w)) (b.toNet (combined w Γ).n (outputWidth Δ).n))
    (.ret (scatter (.wire .here) Δ 0 (by simp [outputWidth])))

def wrap (Γ Δ : List Ty) (n : Nat) (b : Block) : Circuit Γ Δ :=
  .bind (random Γ n) (pureCircuit Γ Δ (randomWidth n) b)

theorem wrap_work (Γ Δ : List Ty) (n : Nat) (b : Block) : (wrap Γ Δ n b).work = b.work := by
  cases n <;> simp [wrap,random,pureCircuit,Circuit.work,Op.work,Op.schedule,
    Schedule.count] <;> exact toNet_exact _ _ _

theorem wrap_coins (Γ Δ : List Ty) (n : Nat) (b : Block) : (wrap Γ Δ n b).coins = n := by
  change 0 + (random Γ n).coins = n
  rw [Nat.zero_add,random_coins]

theorem pure_run (ρ : Env Γ) (v : Val (.bits w)) (b : Block)
    (r : BitVec (pureCircuit Γ Δ w b).coins) (ys : Env Δ)
    (hb : ∀ i < total Δ, b.run ((source Γ w).eval (.cons v ρ)).data.getLsbD i =
      stream (encode ys) i) :
    (pureCircuit Γ Δ w b).run (.cons v ρ) r = ys := by
  let data := ((source Γ w).eval (.cons v ρ)).data
  let z : Val (.bits (outputWidth Δ)) := ⟨(b.toNet (combined w Γ).n (outputWidth Δ).n).eval data⟩
  let env : Env (.bits (outputWidth Δ) :: .bits w :: Γ) := .cons z (.cons v ρ)
  let result : View (.bits (outputWidth Δ) :: .bits w :: Γ) (.bits (outputWidth Δ)) := .wire .here
  have bound : 0+total Δ ≤ (outputWidth Δ).n := by simp [outputWidth]
  change (scatter result Δ 0 bound).map (fun _ u => u.eval env) = ys
  apply scatter_correct
  intro i hi
  rw [Nat.zero_add]
  exact (toNet_correct b _ _ data i (Nat.lt_succ_of_lt hi)).trans (hb i hi)

theorem wrap_correct (ρ : Env Γ) (ys : Env Δ) (n : Nat) (b : Block)
    (r : BitVec (wrap Γ Δ n b).coins)
    (hb : ∀ x : Bus, (∀ i < total Γ+n, x i =
        stream (encode ρ ++ word (r.cast (wrap_coins Γ Δ n b))) i) →
      ∀ i < total Δ, b.run x i = stream (encode ys) i) :
    (wrap Γ Δ n b).run ρ r = ys := by
  let tape := (random Γ n).eval ρ (r.extractLsb' 0 (random Γ n).coins)
  let tail := r.extractLsb' (random Γ n).coins (pureCircuit Γ Δ (randomWidth n) b).coins
  apply pure_run ρ tape b tail ys
  apply hb
  let env : Env (.bits (randomWidth n) :: Γ) := .cons tape ρ
  have h := gather_bit (.wire .here) env ρ (fun v => .prev v) (by intros;rfl)
    (word (r.cast (wrap_coins Γ Δ n b)))
    (by intro i hi;exact random_bit ρ n r (wrap_coins Γ Δ n b) i (by simpa [word] using hi))
  simp only [List.length_append,encode_size,word,List.length_ofFn] at h
  exact h

end SigabaNeo.Fixed.Simulation
