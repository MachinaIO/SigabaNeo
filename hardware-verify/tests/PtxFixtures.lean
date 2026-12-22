import SigabaNeoHardware.Return
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX

namespace PtxFixtures
open Lachesis Lachesis.Front

def source := ".version 8.0\n.target sm_80\n.address_size 64\n.visible .entry zero(.param .u64 a, .param .u64 b, .param .u64 c, .param .u64 d, .param .u64 e, .param .u64 f) { ret; }\n"

def art : BackendArtifact := ⟨.ptx, "zero", source.toUTF8⟩
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

def param (n : String) (i : Nat) : Var := ⟨n,.param,i * 262144,8,8,[]⟩
def kernel : KDecoded :=
  ⟨[(none,.exit),(none,.exit)],[],
    ⟨[param "a" 1,param "b" 2,param "c" 3,param "d" 4,param "e" 5,param "f" 6]⟩,
    none,[],false,false,{}⟩
def program : PtxProgram := ⟨"zero",source,kernel,by decide,by decide⟩

-- The equation generator cannot synthesize this nested match on the pinned toolchain.
-- Prove the unfolding equation explicitly for checked evaluation of the parser.
@[local cbv_eval] theorem commasStep {α : Type}
    (p : List Tok → Except String (α × List Tok)) (n : ℕ) (ts : List Tok) :
    commas.go p n ts = (do
      let (x, ts) ← p ts
      match n, ts with
      | n + 1, .punct ',' :: ts => do
        let (xs,r) ← commas.go p n ts
        pure (x :: xs,r)
      | _, ts => pure ([x],ts)) := by
  cases n with
  | zero => rfl
  | succ n =>
    delta commas.go
    simp only [Nat.brecOn.go, commas.go._f]
    cases h : p ts with
    | error => rfl
    | ok z =>
      rcases z with ⟨x,_|⟨y,l⟩⟩
      · rfl
      cases y with
      | punct c => by_cases hc : c = ','; · subst c; rfl
                   simp [Bind.bind, Except.bind,hc]
      | _ => rfl

set_option cbv.maxSteps 3000000

-- Check the token stream once and reuse it for both front-end passes.
def tokens : List Tok := [.word ".version", .word "8.0", .word ".target", .word "sm_80", .word
  ".address_size", .word "64", .word ".visible", .word ".entry", .word "zero", .punct '(', .word
  ".param", .word ".u64", .word "a", .punct ',', .word ".param", .word ".u64", .word "b", .punct
  ',', .word ".param", .word ".u64", .word "c", .punct ',', .word ".param", .word ".u64", .word
  "d", .punct ',', .word ".param", .word ".u64", .word "e", .punct ',', .word ".param", .word
  ".u64", .word "f", .punct ')', .punct '{', .word "ret", .punct ';', .punct '}']

def chars : List Char := ['.', 'v', 'e', 'r', 's', 'i', 'o', 'n', ' ', '8', '.', '0', '\n',
  '.', 't', 'a', 'r', 'g', 'e', 't', ' ', 's', 'm', '_', '8', '0', '\n', '.', 'a', 'd', 'd',
  'r', 'e', 's', 's', '_', 's', 'i', 'z', 'e', ' ', '6', '4', '\n', '.', 'v', 'i', 's', 'i',
  'b', 'l', 'e', ' ', '.', 'e', 'n', 't', 'r', 'y', ' ', 'z', 'e', 'r', 'o', '(', '.',
  'p', 'a', 'r', 'a', 'm', ' ', '.', 'u', '6', '4', ' ', 'a', ',', ' ', '.', 'p',
  'a', 'r', 'a', 'm', ' ', '.', 'u', '6', '4', ' ', 'b', ',', ' ', '.', 'p', 'a',
  'r', 'a', 'm', ' ', '.', 'u', '6', '4', ' ', 'c', ',', ' ', '.', 'p', 'a', 'r',
  'a', 'm', ' ', '.', 'u', '6', '4', ' ', 'd', ',', ' ', '.', 'p', 'a', 'r', 'a',
  'm', ' ', '.', 'u', '6', '4', ' ', 'e', ',', ' ', '.', 'p', 'a', 'r', 'a', 'm',
  ' ', '.', 'u', '6', '4', ' ', 'f', ')', ' ', '{', ' ', 'r', 'e', 't', ';',
  ' ', '}', '\n']

theorem lexed : lex source = some tokens := by
  have eq : source = String.ofList chars := by rfl
  rw [eq, lex, String.toList_ofList]
  rfl

theorem signature : validParams source "zero" = true := by
  unfold validParams
  rw [lexed]
  cbv

theorem parsed : decodeKernelText source (some "zero") = .ok kernel := by
  unfold decodeKernelText
  rw [lexed]
  cbv

-- Keep the projection reduction abstract over the program to avoid re-evaluating the parser.
theorem fromParse (p : PtxProgram) (sig : validParams p.text p.symbol = true)
    (parse : decodeKernelText p.text (some p.symbol) = .ok p.decoded) :
    ptxSemantics.decode ⟨.ptx, p.symbol, p.text.toUTF8⟩ = some p :=
  decodePtx_of_parse p sig parse

theorem decoded : ptxSemantics.decode art = some program :=
  fromParse program signature parsed

def fits (p : ℕ × ℕ) := p.1 ≤ 7 ∧ 1 ≤ p.2 ∧ p.2 ≤ 16

def layout (count : Fin 2) : AbiLayout Unit Unit where
  numInputs := 0
  numOutputs := 0
  paramCount := 2
  inSizes := Fin.elim0
  outSizes := Fin.elim0
  inAligns := Fin.elim0
  outAligns := Fin.elim0
  scratchBytes := 0
  coinBytes := count.val
  aligns_valid := ⟨fun i => i.elim0, fun i => i.elim0⟩
  aliases_compat := by simp
  footprint_fits := by simp; omega
  encodeIn := fun _ => Fin.elim0
  encodeIn_len := fun _ i => i.elim0
  encodeIn_inj := fun _ _ _ => Subsingleton.elim _ _
  encodeOut := fun _ => Fin.elim0
  encodeOut_len := fun _ i => i.elim0
  decodeVal := fun _ => some ()
  decode_encode := fun _ => rfl

def abi (_ : ℕ × ℕ) := layout 0
-- The uniform byte is supplied by the caller. Every draw returns the same unit value.
def randomAbi (_ : ℕ × ℕ) := layout 1

def params (p : ℕ × ℕ) := [UInt64.ofNat p.1, UInt64.ofNat p.2]
def cfg (p : ℕ × ℕ) : Option PtxLaunchConfig :=
  some ⟨UInt32.ofNat p.2, 1, 1, 1, 1, 1, 0, false⟩
def one : AffineFormula := ⟨1,0,0⟩
def zero : AffineFormula := ⟨0,0,0⟩
def len : AffineFormula := ⟨0,0,1⟩
def spec : TileRangeProfileSpec :=
  ⟨0,7,1,16,0,0,[],[⟨0,1,0⟩,len],[],[],[],[],zero,zero,
    some ⟨len,one,one,one,one,one,zero,false⟩⟩

theorem matchesTiles : MatchesTileRangeSpec (In := fun _ => Unit) (Out := fun _ => Unit)
    fits abi params cfg Prod.mk spec := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro start size _ upper lower limit
  refine ⟨⟨upper,lower,limit⟩, ⟨()⟩, ?_⟩
  simp [abi, layout, params, cfg, spec, len, one, zero, AffineFormula.evalU64,
    AffineFormula.evalU32, AffineFormula.evalNat]

def tiles : AuthorizedProfile (In := fun _ => Unit) (Out := fun _ => Unit)
    fits abi params cfg := .tileRange spec Prod.mk matchesTiles

def config (n : ℕ) : PtxLaunchConfig := ⟨UInt32.ofNat n,1,1,1,1,1,0,false⟩

theorem admits (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 16) (ps : List UInt64)
    (r : ByteArray) (L : PtxHeapLayout 0 0)
    (h : AdmissiblePtxLayout ps.length Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 0 r.size [] L)
    (s : ℕ → Option (Fin 256)) (o : Fin 0 → ℕ → Option (Fin 256)) :
    (abiLaunch (config n) ps Fin.elim0 r Fin.elim0 0 L s o).Admits kernel := by
  let l := abiLaunch (config n) ps Fin.elim0 r Fin.elim0 0 L s o
  have a := h.params_bounds.2.1
  have b := h.inDesc_bounds.2.1
  have c := h.outDesc_bounds.2.1
  have d := h.scratch_bounds.2.1
  have e := h.coins_bounds.2.1
  have f := h.status_bounds.2.1
  refine ⟨⟨?_,by exact of_decide_eq_true rfl,by exact of_decide_eq_true rfl⟩,⟨?_,?_,?_⟩,rfl,?_,?_,?_,?_,.nil,?_,?_,?_⟩
  · change (UInt32.ofNat n).toNat < 2^31
    simp; omega
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · intro p m hm
    change (p,m) ∈ [(param "a" 1,L.paramsAddr),(param "b" 2,L.inViewsDescAddr),
      (param "c" 3,L.outViewsDescAddr),(param "d" 4,L.scratchAddr),
      (param "e" 5,L.coinsAddr),(param "f" 6,L.statusAddr)] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      change _ < 256^8 <;> omega
  · intro A ha
    simp [abiLaunch] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  · intro i j A B ha hb ne
    have get (k : ℕ) (X : Alloc) (hx : l.allocs[k]? = some X) :
        (l.allocs.map (fun z => (z.base,z.size)))[k]! = (X.base,X.size) := by
      have hk := List.getElem?_eq_some_iff.mp hx
      rw [getElem!_pos _ _ (by simpa using hk.choose),List.getElem_map,hk.choose_spec]
    have sep := h.sys_disjoint.1 i j (List.getElem?_eq_some_iff.mp ha).choose
      (List.getElem?_eq_some_iff.mp hb).choose ne
    let ranges := l.allocs.map (fun z => (z.base,z.size))
    change DisjointRange ranges[i]!.1 ranges[i]!.2 ranges[j]!.1 ranges[j]!.2 at sep
    unfold ranges at sep
    rw [get i A ha,get j B hb] at sep
    exact sep
  · intro A _ x t m _ _
    simp only [Vars.locateIn]
    split <;> try split
    all_goals rfl
  · intro p hp; cases hp
  · change (PTX.checkLaunchDirectives [] { grid := ((UInt32.ofNat n).toNat,1,1), block := (1,1,1), cluster := some (1,1,1) }).toOption = some (1,1,1)
    interval_cases n <;> rfl
  · rfl

theorem terminates (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 16) (ps : List UInt64) (r : ByteArray) :
    ptxSemantics.Terminates program (some (config n)) ps 0 0 Fin.elim0 Fin.elim0 r
      Fin.elim0 Fin.elim0 0 [] 0 Fin.elim0 := by
  refine ⟨_,rfl,?_,by exact of_decide_eq_true rfl,by exact of_decide_eq_true rfl,by exact of_decide_eq_true rfl,by exact of_decide_eq_true rfl,by exact of_decide_eq_true rfl,?_⟩
  · simp [config]; omega
  intro L h s o
  let l := abiLaunch (config n) ps Fin.elim0 r Fin.elim0 0 L s o
  let P := l.prog kernel
  have start : ∀ t, Return.Starts (P.env t) := fun _ => rfl
  have init := Return.initial l kernel
  refine ⟨admits n lo hi ps r L ?_ s o,Return.safe P start init,
    ⟨_,(Return.complete P start).1,(Return.complete P start).2,_,_,
      Return.witnessExec P,Return.admitted P⟩,?_⟩
  · have he : (fun i : Fin 0 => (Fin.elim0 i : ByteArray).size) = Fin.elim0 :=
      funext fun i => i.elim0
    rw [he] at h
    exact h
  · intro rs _ runs E G ex adm
    apply Return.output P G runs ex adm start init
    intro k; fin_cases k <;> rfl

def tm (_ : ℕ × ℕ) : SigabaNeo.Machine 0 where
  tapes := 0
  states := 1
  time := 0
  machine := {
    initial := 0
    tr := fun _ _ _ _ _ =>
      .step ⟨0, fun _ => (none, 0), none, none⟩ (fun _ => none) (fun _ => 0) }

theorem runs (p : ℕ × ℕ) : (tm p).run [] = PMF.pure [] := by rfl

def enc (_ : ℕ × ℕ) (_ : Unit) : List Bool := []
theorem inj (p) (_ : fits p) : Function.Injective (enc p) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem safe (p) (h : fits p) : RawMemSafe ptxSemantics program (cfg p) (params p) (abi p) := by
  intro vs r _ _
  have eq : vs = Fin.elim0 := funext fun i => i.elim0
  subst vs
  exact ⟨0,Fin.elim0,.inl rfl,terminates p.2 h.2.1 h.2.2 _ r⟩

theorem det : DetEquiv (In := fun _ => Unit) (Out := fun _ => Unit)
    ptxSemantics fits tm enc enc inj inj abi params cfg art :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, program, decoded,
    fun p h => ⟨safe p h, fun _ =>
      ⟨Fin.elim0, (), terminates p.2 h.2.1 h.2.2 _ _, rfl, runs p⟩⟩⟩

def result (_ : ℕ × ℕ) (o : OpcodeOutcome Unit) : List Bool :=
  match o.toOption with
  | some _ => []
  | none => [true]

theorem resultInj (p) (_ : fits p) : Function.Injective (result p) := by
  intro a b
  cases a <;> cases b <;> simp [result, OpcodeOutcome.toOption]

theorem rand : RandEquiv (In := fun _ => Unit) (Out := fun _ => Unit)
    ptxSemantics fits tm enc result inj resultInj randomAbi params cfg art := by
  refine ⟨fun _ _ => rfl, program, decoded, fun p h => ⟨?_, fun _ => ?_⟩⟩
  · intro vs r _ _
    have eq : vs = Fin.elim0 := funext fun i => i.elim0
    subst vs
    exact ⟨0,Fin.elim0,.inl rfl,terminates p.2 h.2.1 h.2.2 _ r⟩
  refine ⟨fun _ => .ok (), fun r _ => ⟨0, Fin.elim0, terminates p.2 h.2.1 h.2.2 _ r,
    .inl ⟨rfl, (), rfl, rfl⟩⟩, ?_⟩
  change (uniformCoinBytes 1).map (Function.const ByteArray []) = (tm p).run []
  rw [runs]
  exact PMF.map_const _ _

def fixed : AuthorizedProfile (In := fun _ => Unit) (Out := fun _ => Unit)
    fits abi params cfg :=
  .exact ⟨0,0,[],[0,1],[],[],[],[],0,0,some ⟨1,1,1,1,1,1,0,false⟩⟩ (0,1)
    ⟨by decide,by decide,by decide⟩ ⟨()⟩ (by simp [MatchesExactSpec,abi,layout,params,cfg])

def sample : AuthorizedProfile (In := fun _ => Unit) (Out := fun _ => Unit)
    fits randomAbi params cfg :=
  .exact ⟨0,0,[],[0,1],[],[],[],[],0,1,some ⟨1,1,1,1,1,1,0,false⟩⟩ (0,1)
    ⟨by decide,by decide,by decide⟩ ⟨()⟩ (by simp [MatchesExactSpec,randomAbi,layout,params,cfg])

-- One equivalence theorem covers both the fixed launch and the full affine tile range.
def cert : OpcodeAuditCert := ⟨[
  { opId := "zero", backend := .ptx, kind := .det, equivTheorem := ``det,
    profiles := [``fixed,``tiles], specKeyIndex := some 0 },
  { opId := "sample", backend := .ptx, kind := .rand, equivTheorem := ``rand,
    profiles := [``sample], specKeyIndex := some 1 }]⟩
end PtxFixtures

#print axioms PtxFixtures.det
#print axioms PtxFixtures.rand
