import PE.ExpLUT.Practical.CircuitUniformWidth

/-! A single typed entry point for the four stages. Every public array has a
fixed finite shape. The semantic certificate is erased and contains no circuit,
table constructor or wiring function. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open FinitePE BlockSampler SpectralSampler PreimageSampling

inductive Schedule where
  | classical (weights : Vector (Fin (2^64)) 70)
  | indexed (a : Extension.Profile) (extra : ℕ)
  | retry (a : Extension.Profile) (attempts : ℕ)

structure Public where
  p : Params
  factors : Vector (Fin (2^64)) 70
  roots : Vector (Vector (ℤ × ℤ) p.n) p.n
  baseQ : ℤ
  alphaQ : ℤ
  crossQ : ℤ
  bottomQ : ℤ
  seedCut : ℕ
  roundSigma : ℕ
  digits : Vector (Vector (Vector ℕ p.digitsPerLimb) p.n) p.qPrimes.length
  schedule : Schedule

namespace Public
variable (D : Public)
def data : KeyNet.Data D.p where
  roots i j := D.roots[i.val][j.val]
  baseQ := D.baseQ
  alphaQ := D.alphaQ
  crossQ := D.crossQ
  bottomQ := D.bottomQ
  seedCut := D.seedCut
  roundSigma := D.roundSigma
  digitSigma e := D.digits[e.1.val][e.2.1.val][e.2.2.val]

def table : BlockSampler.Factors := fun i => D.factors[i.val]

def pack {p : Params} (d : KeyNet.Data p) (f : BlockSampler.Factors) (s : Schedule) : Public :=
  ⟨p,Vector.ofFn f,Vector.ofFn fun i => Vector.ofFn (d.roots i),d.baseQ,d.alphaQ,
   d.crossQ,d.bottomQ,d.seedCut,d.roundSigma,Vector.ofFn fun i => Vector.ofFn fun j =>
     Vector.ofFn fun l => d.digitSigma (i,j,l),s⟩

@[simp] theorem pack_data {p : Params} (d : KeyNet.Data p) (f : BlockSampler.Factors) (s : Schedule) :
    (pack d f s).data = d := by simp only [pack,data,Vector.getElem_ofFn]

@[simp] theorem pack_table {p : Params} (d : KeyNet.Data p) (f : BlockSampler.Factors) (s : Schedule) :
    (pack d f s).table = f := by funext i; simp only [pack,table,Vector.getElem_ofFn]

structure Certificate where
  spec : Erased (Profile D.p)
  fits : Fits D.p
  matchesData : KeyNet.Matches D.data spec.out
  initialized : Initialized spec.out D.table

@[macro_inline] def certify {P : Profile D.p} (h : Fits D.p)
    (v : KeyNet.Matches D.data P) (z : Initialized P D.table) : D.Certificate :=
  ⟨Erased.mk P,h,by simpa only [Erased.out_mk],by simpa only [Erased.out_mk]⟩

variable (c : D.Certificate)

def input : KeyNet.InputData D.p := ⟨D.data,c.spec,c.matchesData,0,D.p.mBar,Precision.unconditional _⟩

theorem init : Initialized (D.input c).profile D.table := by
  rw [KeyNet.InputData.eq]
  exact c.initialized

def weights : BlockSampler.Factors :=
  match D.schedule with
  | .classical w => fun i => w[i]
  | _ => FinitePE.factors

end Public

inductive StageId where | setup | keyGen | enc | dec

structure Image where
  coins : ℕ
  inputs : ℕ
  budget : ℕ
  file : File coins inputs budget

def Image.build {m n u : ℕ} (b : File m n u) : Image := ⟨m,n,u,b⟩

def Image.Realizes (b : Image) (s : Stage) : Prop :=
  ∃ u, ∃ f : File s.coinCount s.inputBound u, b = Image.build f ∧ Valid s u f

theorem Valid.realizes {s : Stage} {u : ℕ} {b : File s.coinCount s.inputBound u}
    (v : Valid s u b) : (Image.build b).Realizes s := ⟨_,_,rfl,v⟩

def select (C : Core p) : StageId → Stage
  | .setup => C.setup
  | .keyGen => C.keyGen
  | .enc => C.enc
  | .dec => C.dec

namespace Public
variable (D : Public) (c : D.Certificate)

noncomputable def specCore (P : Profile D.p) (z : Initialized P D.table) (s : Schedule) : Core D.p :=
  let g := generated P D.table z
  match s with
  | .classical w => FinitePE.core c.fits P (fun i => w[i]) g
  | .indexed a r => Extension.indexedCore c.fits P g a r
  | .retry a r => ColumnRetry.core c.fits P g r a

noncomputable def target : Core D.p :=
  D.specCore c c.spec.out c.initialized D.schedule

private theorem transfer {P Q : Profile D.p} (z : Initialized P D.table) (y : Initialized Q D.table)
    (h : P = Q) (s : Schedule) : D.specCore c P z s = D.specCore c Q y s := by
  cases h
  rfl

def keyImage : Image :=
  let z := D.init c
  let q := KeyNet.widths c.fits z
  match D.schedule with
  | .classical w => Image.build (KeyNet.classicalFile c.fits z (fun i => w[i]) q.1 q.2)
  | .indexed a r => Image.build (KeyNet.Indexed.indexedFile c.fits q.1 q.2 z a r)
  | .retry a r => Image.build (KeyNet.Indexed.retryFile c.fits q.1 q.2 z a r)

def generate : StageId → Image
  | .setup => Image.build (setupFile c.fits D.weights)
  | .keyGen => D.keyImage c
  | .enc => Image.build (encFile c.fits D.weights)
  | .dec => Image.build (decFile c.fits)

theorem key_correct : (D.keyImage c).Realizes (D.target c).keyGen := by
  let z := D.init c
  have q := KeyNet.widths c.fits z
  have e : (D.input c).profile = c.spec.out := (D.input c).eq
  rw [target,← transfer D c z c.initialized e]
  unfold keyImage
  cases D.schedule with
  | classical w => exact (KeyNet.classical_valid c.fits z (fun i => w[i]) q.1 q.2).realizes
  | indexed a r => exact (KeyNet.Indexed.indexed_valid c.fits q.1 q.2 z a r).realizes
  | retry a r => exact (KeyNet.Indexed.retry_valid c.fits q.1 q.2 z a r).realizes

theorem correct (j : StageId) : (D.generate c j).Realizes (select (D.target c) j) := by
  cases j with
  | keyGen => exact D.key_correct c
  | setup =>
    unfold generate target weights
    cases D.schedule <;> exact (setup_valid c.fits _).realizes
  | enc =>
    unfold generate target weights
    cases D.schedule <;> exact (enc_valid c.fits _).realizes
  | dec =>
    unfold generate target
    cases D.schedule <;> exact (dec_valid c.fits).realizes

end Public
end ExpLUTSaved.Uniform
