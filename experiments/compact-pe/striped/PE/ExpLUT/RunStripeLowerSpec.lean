import PE.ExpLUT.RunStripeTransform
import PE.ExpLUT.RunBlockBridge

/-!
# Relating the scratch bank to the circuit store

Every coefficient in a scratch buffer is stored as its canonical word.
A step may update any of those buffers, while preserving every other lookup.
The four leaf specifications below expose the complete circuit-run equality.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

variable {D : Dims} {κ S : ℕ} {p : Plan} {e : Env} {s t : Bank D} {b : String}
  {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  {H : Handler m}

theorem FitsRef.name {r : Ref} {n : ℕ} (h : FitsRef D κ p e r n) :
    r.buf ∈ scratchNames := by
  by_contra hn
  simp only [scratchNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have hc : cap D p r.buf = 0 := by
    obtain ⟨⟨a,b,c,d⟩,h⟩ := hn
    simp [cap,a,b,c,d,h]
  have := h.1
  have := h.2
  omega

def bytes (p : Plan) (s : Bank D) (b : String) : Array ℕ :=
  Array.ofFn fun j : Fin (cap D p b) => (s b j.val).val

@[simp] theorem bytes_size (p : Plan) (s : Bank D) (b : String) :
    (bytes p s b).size = cap D p b := by simp [bytes]

theorem word_bound (x : ZMod D.q) : x.val < 2 ^ D.K :=
  Schoolbook.word_lt x (x.val) (by rw [Schoolbook.word_eq]; simp)

def Stored (p : Plan) (s : Bank D) (a : Store) : Prop :=
  ∀ b ∈ scratchNames, a.lookup b = some (bytes p s b)

theorem Stored.atRef {a : Store} {r : Ref} {n : ℕ} (ha : Stored p s a)
    (hr : FitsRef D κ p e r n) : a.lookup r.buf = some (bytes p s r.buf) :=
  ha r.buf hr.name

def Frame (a a' : Store) := ∀ b ∉ scratchNames, a'.lookup b = a.lookup b

def BuffersOK (S : ℕ) := ∀ b ∈ scratchNames, (explutCircuit S).buffer? b =
  some (⟨b,scratchSize b,"K"⟩ : Buffer)

def Realizes (S κ : ℕ) (H : Handler m) (p : Plan) (e : Env)
    (n : Node) (s t : Bank D) : Prop :=
  ∀ a : Store, Stored p s a → ∃ a',
    (Node.run (explutCircuit S) κ H n e a : m Store) = pure a' ∧ Stored p t a' ∧ Frame a a'

def ReadSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} {r : Ref}, FitsRef D κ p e r →
    ((bytes p s r.buf).toList.drop (r.idx.eval κ e)).take 1 = [(get s κ e r).val]

def WriteSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} {a : Store} {r : Ref}
    (x : ZMod D.q), Stored p s a → FitsRef D κ p e r →
    let a' := a.put r.buf (wr (bytes p s r.buf) (r.idx.eval κ e) [x.val])
    Stored p (set s κ e r x) a' ∧ Frame a a'

def CopySpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {p : Plan} {e : Env} {s : Bank D} {z x : Ref} {sz : Size} {n : ℕ}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m}, BuffersOK S → e "K" = D.K → sz.eval κ e = n →
    FitsRef D κ p e z n → FitsRef D κ p e x n →
    Realizes S κ H p e (.copy z x sz) s (writeRange s z.buf (z.idx.eval κ e) n
      (fun j => s x.buf (x.idx.eval κ e + j)))

def BinarySpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {p : Plan} {e : Env} {s : Bank D} {z x y : Ref} {o : Op}
    {c : ZMod D.q → ZMod D.q → ZMod D.q} {ok : ZMod D.q → Prop}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m}, BuffersOK S → H.coins 0 = pure [] → e "K" = D.K →
    FitsRef D κ p e z → FitsRef D κ p e x → FitsRef D κ p e y →
    altGood D o c ok → ok (get s κ e x) →
    Realizes S κ H p e (.call o ["K"] [x,y] [z]) s
      (set s κ e z (c (get s κ e x) (get s κ e y)))

def DigitSpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {p : Plan} {e : Env} {s : Bank D} {z x : Ref} {i : Size}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m}, BuffersOK S → H.coins 0 = pure [] → e "K" = D.K →
    FitsRef D κ p e z → FitsRef D κ p e x →
    Realizes S κ H p e (.call ⟨WideDigit,WideDigit.tm⟩ ["K",1,i] [x] [z]) s
      (set s κ e z (slice 1 (i.eval κ e) (get s κ e x).val))

def SelectSpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {p : Plan} {e : Env} {s : Bank D} {z c x y : Ref}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m}, BuffersOK S → e "K" = D.K →
    FitsRef D κ p e z → FitsRef D κ p e c → FitsRef D κ p e x → FitsRef D κ p e y →
    Realizes S κ H p e (.select z c x y) s (set s κ e z
      (if get s κ e c = 0 then get s κ e y else get s κ e x))

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
