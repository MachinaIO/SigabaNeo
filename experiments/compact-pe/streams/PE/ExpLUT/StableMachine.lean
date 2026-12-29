import PE.ExpLUT.Impl.PaddedFlood

/-! # Stable selection and scatter with two sequential heads -/

namespace AdvancedCryptography.ExpLUT.Arch.StableRoute
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines
open FrameRead (Word Cmd changeTape readNext readEnd clearLast)
open PaddedFlood (idle right left erase overwrite)

/- The two parameters are idle. Each of the two controls has two rails.
A bit is selected when its rails differ. The output overwrites the first
rail of the destination. A pending bit waits for the next selected position.
Each step consumes either one source bit or one destination bit. -/

abbrev Target := Bool × Bool
abbrev Source := Bool × Bool × Bool

def gather : List Source → Word
  | [] => []
  | (a,b,x)::s => if a ^^ b then x :: gather s else gather s

def scatter : List Target → Word → Word
  | [], _ => []
  | (a,b)::d, xs =>
    if a ^^ b then xs.headD false :: scatter d xs.tail else false :: scatter d xs

theorem length_scatter (d : List Target) (x : Word) : (scatter d x).length = d.length := by
  induction d generalizing x with
  | nil => rfl
  | cons h t ih => cases h; rw [scatter]; split <;> simp [ih]

inductive Phase
  | route (pending : Option Bool)
  | rewind
  deriving Fintype

abbrev Act := Action 7 Bool Phase
abbrev Config := Cfg 7 Bool Phase []

def act (q : Option Phase) (a b c : Cmd) : Act :=
  ⟨.zero,fun i => if i = 2 then a else if i = 3 then b else if 4 ≤ i.val then c else idle,
    none,q⟩

def emit (b : Bool) : Cmd := (some (some b),.pos)

def delta : Phase → Option Bool → Option Bool → Option Bool → Option Bool → Option Bool → Act
  | .rewind, none, _, _, _, _ => act none right right right
  | .rewind, some _, _, _, _, _ => act (some .rewind) left erase erase
  | .route _, none, _, none, _, _ => act (some .rewind) left left left
  | .route _, none, _, some _, _, _ => act (some (.route none)) idle idle right
  | .route none, some _, _, some a, b, x =>
    act (some (.route (if a ^^ b.getD false then x else none))) idle idle right
  | .route u, some a, b, _, _, _ =>
    if a ^^ b.getD false then act (some (.route none)) (emit (u.getD false)) right idle
    else act (some (.route u)) (emit false) right idle

def tm : MultiTapeTM 7 Bool Phase where
  q₀ := .route none
  Tr := fun q _ w a => a = delta q (w 2) (w 3) (w 4) (w 5) (w 6)
  deterministic := fun _ _ _ => ⟨_,rfl,fun _ h => h⟩

noncomputable abbrev step : Config → Config := MultiTapeTM.step (tm := tm)

theorem step_rel (c : Config) : tm.Step c (step c) := by
  unfold step MultiTapeTM.step
  generalize_proofs e
  exact (Exists.choose_spec e).1

variable (p r : Word)

def cfg (q : Option Phase) (a b c d x : Word) (i j : ℤ) : Config :=
  ⟨q,1,fun k => tapeOfList (if k = 0 then p else if k = 1 then r else
    if k = 2 then a else if k = 3 then b else if k = 4 then c else if k = 5 then d else x),
    fun k => if k = 2 ∨ k = 3 then i else if 4 ≤ k.val then j else 0,[]⟩

theorem transition {a b c d x a' b' c' d' x' : Word} {q : Phase} {q' : Option Phase}
    {i j i' j' : ℤ} {u v w : Cmd} {A B C D X : Option Bool}
    (ra : tapeOfList a i = A) (rb : tapeOfList b i = B)
    (rc : tapeOfList c j = C) (rd : tapeOfList d j = D) (rx : tapeOfList x j = X)
    (cmd : delta q A B C D X = act q' u v w)
    (ha : changeTape a i u.1 = tapeOfList a')
    (hb : changeTape b i v.1 = tapeOfList b')
    (hc : changeTape c j w.1 = tapeOfList c')
    (hd : changeTape d j w.1 = tapeOfList d')
    (hx : changeTape x j w.1 = tapeOfList x')
    (hi : i + (u.2 : ℤ) = i') (hj : j + (w.2 : ℤ) = j') (hu : v.2 = u.2) :
    step (cfg p r (some q) a b c d x i j) = cfg p r q' a' b' c' d' x' i' j' := by
  have hs := step_rel (cfg p r (some q) a b c d x i j)
  rw [MultiTapeNTM.Step,show (cfg p r (some q) a b c d x i j).state = some q from rfl] at hs
  obtain ⟨z,hz,eq⟩ := hs
  change z = delta q (tapeOfList a i) (tapeOfList b i) (tapeOfList c j)
    (tapeOfList d j) (tapeOfList x j) at hz
  rw [ra,rb,rc,rd,rx,cmd] at hz
  rw [eq,hz]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext k
    fin_cases k
    · rfl
    · rfl
    · rcases u with ⟨_ | _,_⟩ <;> exact ha
    · rcases v with ⟨_ | _,_⟩ <;> exact hb
    · rcases w with ⟨_ | _,_⟩ <;> exact hc
    · rcases w with ⟨_ | _,_⟩ <;> exact hd
    · rcases w with ⟨_ | _,_⟩ <;> exact hx
  · funext k
    fin_cases k
    · rfl
    · rfl
    · exact hi
    · change i + (v.2 : ℤ) = i'
      rwa [hu]
    · exact hj
    · exact hj
    · exact hj

def front (u : Option Bool) (a b c d x : Word) (t : List Target) (s : List Source) : Config :=
  cfg p r (some (.route u))
    (a ++ t.map Prod.fst) (b ++ t.map Prod.snd)
    (c ++ s.map Prod.fst) (d ++ s.map (fun e => e.2.1)) (x ++ s.map (fun e => e.2.2))
    a.length c.length

def atEnd (a b c d x : Word) : Config :=
  cfg p r (some .rewind) a b c d x (a.length-1 : ℤ) (c.length-1 : ℤ)

theorem finish (u : Option Bool) (a b c d x : Word) :
    step (front p r u a b c d x [] []) = atEnd p r a b c d x := by
  simp only [front,atEnd,List.map_nil,List.append_nil]
  exact transition p r (u := left) (v := left) (w := left) (readEnd _) rfl (readEnd _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end AdvancedCryptography.ExpLUT.Arch.StableRoute
