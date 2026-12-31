import SigabaNeoStd.GPU.PTX.Block.WarpAlu
import SigabaNeoStd.GPU.PTX.Block.Shuffle
import SigabaNeoStd.GPU.PTX.Block.WarpSegment

namespace PtxSym.Block.Warp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Check a straight-line warp program. All arithmetic refers directly to
Lachesis, including any carry temporaries introduced during lowering. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def localOp : AluOp → Bool
  | .mov | .pack _ | .cvt .. | .setp .. | .add _ | .sub _ | .mulLo _
  | .mulHi .. | .mulWide .. | .madLo _ | .and _ | .or _ | .xor _ | .shl _
  | .shr .. | .selp | .not _ | .brev _ | .bfind .. | .popc _ | .clz _ => true
  | _ => false

theorem defined {o : AluOp} (h : localOp o) (xs : List ℕ) : o.unspec xs = none := by
  cases o <;> first | rfl | cases h

def single (i : PInstr) (pc : ℕ) (ρ : Bank) (K : Bank → Prop) : Prop :=
  match i with
  | (none,.alu o d as) =>
    match args ρ as with
    | some vs => if localOp o && Nat.beq as.length o.arity then K ((d,compute o vs)::ρ) else False
    | none => False
  | (none,.unpack w [lo,hi] (.reg a)) =>
    match find ρ a with
    | some x => K ((hi,piece x w w)::(lo,piece x 0 w)::ρ)
    | none => False
  | (none,.shfl md d p (.reg a) (.reg b) (.reg c) (.reg m)) =>
    match find ρ a,find ρ b,find ρ c,find ρ m with
    | some x,some bv,some cv,some mask =>
      (∀ k, mask k % 2^32 = full) ∧ K ((p,valid md bv cv)::(d,shuffled md x bv cv)::ρ)
    | _,_,_,_ => False
  | (none,.vote mode d (.reg a) neg (.reg m)) =>
    match find ρ a,find ρ m with
    | some x,some mask =>
      (∀ k, mask k % 2^32 = full) ∧ K ((d,fun _ => voteOf mode (send pc (predicate x neg)))::ρ)
    | _,_ => False
  | _ => False

def check : List PInstr → ℕ → Bank → (Bank → Prop) → Prop
  | [],_,ρ,K => K ρ
  | i::is,pc,ρ,K => single i pc ρ (fun σ => check is (pc+1) σ K)

variable {T : Type} [Fintype T] {P : Machine T} {g : T → Prop} {x : State T}
  {C : List PInstr} {ρ σ : Bank} {i : PInstr} {pc : ℕ} {K : Bank → Prop}

def collective : PInstr → Bool
  | (none,.shfl ..) | (none,.vote ..) => true
  | _ => false

def Local (P : Machine T) (g : T → Prop) (pc : ℕ) (ρ : Bank) (q : ℕ) (σ : Bank) :=
  ∀ t, g t → ∀ s, Holds (P.env t) s pc ρ → ∀ M : Mem,
    ∃ z, Lane P t blank M M s z blank ∧ Holds (P.env t) z q σ

def MeetAt (P : Machine T) (g : T → Prop) (pc : ℕ) (ρ : Bank) :=
  ∀ t, g t → ∀ s, Holds (P.env t) s pc ρ → reached (P.env t) s (.exchange .warp)

omit [Fintype T] in
theorem split_one (code : ∀ t, g t → (P.env t).code[pc]? = some i)
    (ok : single i pc ρ K) :
    (collective i = false ∧ ∃ σ, Local P g pc ρ (pc+1) σ ∧ K σ) ∨
    (MeetAt P g pc ρ ∧ ∃ σ o, (∀ t, g t → ∀ s, Holds (P.env t) s pc ρ →
      ∃ z, Exchange .warp (P.env t) s o z ∧ Holds (P.env t) z (pc+1) σ) ∧ K σ) := by
  unfold single at ok
  split at ok
  · split at ok
    · rename_i hv
      split at ok
      · rename_i op
        obtain ⟨ho,ha⟩ := Bool.and_eq_true_iff.mp op
        exact .inl ⟨rfl,_,fun t ht _ hs _ =>
          alu hs (code _ ht) (Nat.eq_of_beq_eq_true ha) hv (fun _ => defined ho _),ok⟩
      · contradiction
    · contradiction
  · split at ok
    · rename_i hx
      exact .inl ⟨rfl,_,fun t ht _ hs _ => unpack hs (code _ ht) hx,ok⟩
    · contradiction
  · split at ok
    · rename_i hx hb hv hm
      refine .inr ⟨?_,_,_,fun t ht _ hs =>
        shuffle hs (code _ ht) hx hb hv hm (ok.1 _),ok.2⟩
      intro t ht s hs
      exact (shuffle hs (code _ ht) hx hb hv hm (ok.1 _)).choose_spec.1.site
    · contradiction
  · split at ok
    · rename_i hx hm
      refine .inr ⟨?_,_,_,fun t ht _ hs => vote hs (code _ ht) hx hm (ok.1 _),ok.2⟩
      intro t ht s hs
      exact (vote hs (code _ ht) hx hm (ok.1 _)).choose_spec.1.site
    · contradiction
  · contradiction

theorem check_one (grp : Full P g) (h : Pending P g x pc ρ)
    (code : ∀ t, g t → (P.env t).code[pc]? = some i)
    (ok : single i pc ρ K) :
    ∃ y σ, Segment P g x y ∧ Pending P g y (pc+1) σ ∧ K σ := by
  rcases split_one code ok with ⟨_,σ,step,k⟩ | ⟨_,σ,o,step,k⟩
  · exact ⟨x,σ,Segment.refl _ _ _,h.localStep (fun t ht s hs => step t ht s hs _),k⟩
  · obtain ⟨y,go,hy⟩ := h.sync grp step
    exact ⟨y,σ,go,hy,k⟩

theorem checked (grp : Full P g) (h : Pending P g x pc ρ)
    (code : ∀ t, g t → ∀ j < C.length, (P.env t).code[pc+j]? = C[j]?)
    (ok : check C pc ρ K) :
    ∃ y σ, Segment P g x y ∧ Pending P g y (pc+C.length) σ ∧ K σ := by
  induction C generalizing x pc ρ with
  | nil => exact ⟨x,ρ,Segment.refl _ _ _,h,ok⟩
  | cons i is ih =>
    rw [check] at ok
    obtain ⟨y,σ,go,hy,more⟩ := check_one grp h (fun t ht => code t ht 0 (by simp)) ok
    obtain ⟨z,τ,run,hz,post⟩ := ih hy (fun t ht j hj => by
      rw [show pc+1+j = pc+(j+1) by omega,code t ht _ (by simp [hj])]
      rfl) more
    rw [List.length_cons,show pc+(is.length+1) = pc+1+is.length by omega]
    exact ⟨z,τ,go.chain run,hz,post⟩

/-- Split just before the first collective. This allows the scheduler to
interleave the loads and stores of the prefix with these local instructions. -/
theorem pause (grp : Full P g)
    (code : ∀ t, g t → ∀ j < C.length, (P.env t).code[pc+j]? = C[j]?)
    (hit : C.any collective = true) (ok : check C pc ρ K) :
    ∃ q σ, Local P g pc ρ q σ ∧ MeetAt P g q σ ∧
      ∀ x, Pending P g x q σ → ∃ y τ, Segment P g x y ∧ Pending P g y (pc+C.length) τ ∧ K τ := by
  induction C generalizing pc ρ with
  | nil => contradiction
  | cons i is ih =>
    rw [check] at ok
    rcases split_one (i := i) (fun t ht => code t ht 0 (by simp)) ok with
      ⟨h,δ,step,k⟩ | ⟨meet,_⟩
    · obtain ⟨q,σ,next,meet,run⟩ := ih (fun t ht j hj => by
        rw [show pc+1+j = pc+(j+1) by omega,code t ht _ (by simp [hj])]
        rfl) (by simpa [h] using hit) k
      rw [List.length_cons,show pc+(is.length+1) = pc+1+is.length by omega]
      refine ⟨q,σ,?_,meet,run⟩
      intro t ht s hs M
      obtain ⟨u,a,hu⟩ := step t ht s hs M
      obtain ⟨z,b,hz⟩ := next t ht u hu M
      exact ⟨z,a.before b,hz⟩
    · exact ⟨pc,ρ,fun _ _ s hs _ => ⟨s,.nil s,hs⟩,meet,fun _ h => checked grp h code ok⟩

end PtxSym.Block.Warp
