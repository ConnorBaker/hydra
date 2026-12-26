module

public import Lean.Data.Json
public import HydraFoundation.Hex

/-! Error-accumulating applicative configuration validation (`Validate`), JSON
object field combinators, canonical/tagged JSON helpers, path checks, `HexBytes`
JSON instances, and `ReaderT`/`ExceptT` configuration runners. -/

@[expose] public section

namespace Hydra.Hex.HexBytes

instance : Lean.ToJson Hydra.Hex.HexBytes where
  toJson value := .str value.toHex

instance : Lean.FromJson Hydra.Hex.HexBytes where
  fromJson? json := do
    let text ← json.getStr?
    match ofHex? text with
    | some value => .ok value
    | none => .error "expected canonical lowercase hexadecimal string"

end Hydra.Hex.HexBytes

namespace Hydra.Config

open Lean (Json FromJson ToJson fromJson? toJson)

/-- Error-accumulating validation result.
Unlike `Except`, `<*>` collects errors from both independent branches. -/
inductive Validate (ε : Type u) (α : Type v) where
  | ok (value : α)
  | error (errors : Array ε)
  deriving Repr, DecidableEq, Inhabited

namespace Validate

/-- Construct a single-error validation failure. -/
def fail {ε : Type u} {α : Type v} (err : ε) : Validate ε α :=
  .error #[err]

/-- Map a function over a valid result while preserving accumulated errors. -/
def map {ε : Type u} {α : Type v} {β : Type w} (f : α → β) : Validate ε α → Validate ε β
  | .ok value => .ok (f value)
  | .error errors => .error errors

/-- Apply a validated function to a validated argument, combining errors from
both branches when both fail. -/
def seq {ε : Type u} {α : Type v} {β : Type w}
    (vf : Validate ε (α → β)) (va : Unit → Validate ε α) : Validate ε β :=
  match vf, va () with
  | .ok f, .ok a => .ok (f a)
  | .error e1, .error e2 => .error (e1 ++ e2)
  | .error e, _ => .error e
  | _, .error e => .error e

instance {ε : Type u} : Functor (Validate ε) where
  map := Validate.map

instance {ε : Type u} : Applicative (Validate ε) where
  pure := Validate.ok
  seq := Validate.seq

/-- Sequential dependent validation step after independent field checks pass. -/
def andThen {ε : Type u} {α : Type v} {β : Type w}
    (v : Validate ε α) (next : α → Validate ε β) : Validate ε β :=
  match v with
  | .ok value => next value
  | .error errors => .error errors

/-- Transform every accumulated error value. -/
def mapErrors {ε : Type u} {δ : Type u'} {α : Type v}
    (f : ε → δ) : Validate ε α → Validate δ α
  | .ok value => .ok value
  | .error errors => .error (errors.map f)

/-- Lift an `Except` result into `Validate`. -/
def ofExcept {ε : Type u} {α : Type v} : Except ε α → Validate ε α
  | .ok value => .ok value
  | .error err => .error #[err]

/-- Render any accumulated errors back into an `Except`. -/
def toExcept {ε : Type u} {σ : Type w} {α : Type v}
    (render : Array ε → σ) : Validate ε α → Except σ α
  | .ok value => .ok value
  | .error errors => .error (render errors)

/-- Join accumulated string errors with `sep` into `Except String`. -/
def toExceptString {α : Type v} (v : Validate String α) (sep : String := "; ") :
    Except String α :=
  v.toExcept fun errors => String.intercalate sep errors.toList

/-- Record `err` unless `cond` holds. -/
def guard {ε : Type u} (cond : Bool) (err : ε) : Validate ε Unit :=
  if cond then .ok () else .error #[err]

/-- Return `value` when `cond` holds, otherwise record `err`. -/
def ensure {ε : Type u} {α : Type v} (cond : Bool) (err : ε) (value : α) : Validate ε α :=
  if cond then .ok value else .error #[err]

/-- Validate every element of `xs`, accumulating failures across all elements. -/
def traverse {ε : Type u} {α : Type v} {β : Type w}
    (f : α → Validate ε β) (xs : Array α) : Validate ε (Array β) :=
  xs.foldl (init := .ok (Array.emptyWithCapacity xs.size)) fun acc x =>
    Array.push <$> acc <*> f x

/-- Sequence an array of independent validations, collecting all errors. -/
def all {ε : Type u} {α : Type v} (xs : Array (Validate ε α)) : Validate ε (Array α) :=
  traverse id xs

end Validate

/-- Parsed JSON object map returned by `Lean.Json.getObj?`. -/
abbrev JsonObj := Std.TreeMap.Raw String Json compare

/-- Decode a required JSON object field with a custom `Validate` decoder,
prefixing errors with the field name. -/
def fieldWith {α : Type} (obj : JsonObj) (key : String)
    (decode : Json → Validate String α) : Validate String α :=
  match obj.get? key with
  | some raw => (decode raw).mapErrors fun err => s!"{key}: {err}"
  | none => .fail s!"missing required field '{key}'"

/-- Decode a required JSON object field using `FromJson`. -/
def field {α : Type} [FromJson α] (obj : JsonObj) (key : String) : Validate String α :=
  fieldWith obj key fun raw => Validate.ofExcept (fromJson? raw)

/-- Decode an optional JSON object field (`none` when absent or `null`) with a
custom `Validate` decoder. -/
def optFieldWith {α : Type} (obj : JsonObj) (key : String)
    (decode : Json → Validate String α) : Validate String (Option α) :=
  match obj.get? key with
  | none => .ok none
  | some .null => .ok none
  | some raw => (some <$> decode raw).mapErrors fun err => s!"{key}: {err}"

/-- Decode an optional JSON object field (`none` when absent or `null`) using
`FromJson`. -/
def optField {α : Type} [FromJson α] (obj : JsonObj) (key : String) :
    Validate String (Option α) :=
  match obj.get? key with
  | none => .ok none
  | some raw => (Validate.ofExcept (fromJson? (α := Option α) raw)).mapErrors fun err =>
      s!"{key}: {err}"

/-- Decode an optional JSON object field, falling back to `default` when absent
(explicit `null` is rejected unless `α` itself accepts `null`). -/
def fieldD {α : Type} [FromJson α] (obj : JsonObj) (key : String) (default : α) :
    Validate String α :=
  match obj.get? key with
  | none => .ok default
  | some raw => (Validate.ofExcept (fromJson? raw)).mapErrors fun err => s!"{key}: {err}"

/-- Decode a JSON array while accumulating errors across all elements. -/
def decodeArray {α : Type} (json : Json) (decode : Json → Validate String α) :
    Validate String (Array α) :=
  match json.getArr? with
  | .ok items => Validate.traverse decode items
  | .error err => .fail err

/-- Accumulate `formatKey key` for each key in `obj` that is not in `allowed`
or (when `allowNull` is `false`) has a `null` value. -/
def checkFields (obj : JsonObj) (allowed : Array String)
    (formatKey : String → String := fun key => s!"unexpected field '{key}'")
    (allowNull : Bool := true) : Validate String Unit :=
  let unexpected := obj.foldl (init := #[]) fun acc key value =>
    if allowed.contains key && (allowNull || value != .null) then acc else acc.push (formatKey key)
  if unexpected.isEmpty then .ok () else .error unexpected

/-- Accumulate an error for each key in `obj` not present in `allowed`. -/
def rejectUnknownFields (obj : JsonObj) (allowed : Array String) : Validate String Unit :=
  checkFields obj allowed

/-- Parse a JSON value as an object and run an error-accumulating validator. -/
def decodeObj {α : Type} (json : Json) (decode : JsonObj → Validate String α)
    (sep : String := "; ") : Except String α := do
  let obj ← json.getObj?
  (decode obj).toExceptString sep

/-- Require `json` to be an object whose keys satisfy `checkFields`. -/
def onlyFieldsJson (json : Json) (allowed : Array String)
    (formatKey : String → String := fun key => s!"unexpected field '{key}'")
    (allowNull : Bool := true) : Validate String JsonObj :=
  match json.getObj? with
  | .ok obj => checkFields obj allowed formatKey allowNull *> .ok obj
  | .error err => .fail err

/-- Parse `json` as an object, validate keys with `checkFields`, and run `decode`. -/
def decodeStrictObj {α : Type} (json : Json) (allowed : Array String)
    (decode : JsonObj → Validate String α)
    (formatKey : String → String := fun key => s!"unexpected field '{key}'")
    (allowNull : Bool := true) (sep : String := "; ") : Except String α :=
  decodeObj json (fun obj => checkFields obj allowed formatKey allowNull *> decode obj) sep

/-- Validate a numeric TCP port in `1..65535`. -/
def validatePort (port : Nat) (label : String := "port") : Validate String UInt16 :=
  if 0 < port && port < UInt16.size then .ok port.toUInt16
  else .fail s!"invalid {label}"

/-- Decode a required JSON object field holding a numeric TCP port in `1..65535`. -/
def portField (obj : JsonObj) (key : String) (label : String := key) : Validate String UInt16 :=
  fieldWith obj key fun raw =>
    (Validate.ofExcept (fromJson? (α := Nat) raw)).andThen fun n => validatePort n label

/-- Error-accumulating JSON object decoder that records every declared field key
so unknown keys are rejected automatically without a separate `allowed` list. -/
structure SchemaObj (α : Type) where
  /-- Field keys declared by this decoder. -/
  keys : Array String
  /-- Error-accumulating decoder over the parsed JSON object. -/
  run : JsonObj → Validate String α

namespace SchemaObj

instance : Functor SchemaObj where
  map f s := ⟨s.keys, fun obj => f <$> s.run obj⟩

instance : Applicative SchemaObj where
  pure a := ⟨#[], fun _ => .ok a⟩
  seq sf sa :=
    let a := sa ()
    ⟨sf.keys ++ a.keys, fun obj => sf.run obj <*> a.run obj⟩

/-- Declare additional accepted field names without decoding a value. -/
def allow (keys : Array String) : SchemaObj Unit :=
  ⟨keys, fun _ => .ok ()⟩

/-- Decode a required field with a custom `Validate` decoder and record `key`. -/
def fieldWith {α : Type} (key : String) (decode : Json → Validate String α) : SchemaObj α :=
  ⟨#[key], fun obj => Hydra.Config.fieldWith obj key decode⟩

/-- Decode a required field via `FromJson` and record `key`. -/
def field {α : Type} [FromJson α] (key : String) : SchemaObj α :=
  ⟨#[key], fun obj => Hydra.Config.field obj key⟩

/-- Decode an optional field (`none` when absent or `null`) with a custom decoder and record `key`. -/
def optFieldWith {α : Type} (key : String) (decode : Json → Validate String α) :
    SchemaObj (Option α) :=
  ⟨#[key], fun obj => Hydra.Config.optFieldWith obj key decode⟩

/-- Decode an optional field (`none` when absent or `null`) via `FromJson` and record `key`. -/
def optField {α : Type} [FromJson α] (key : String) : SchemaObj (Option α) :=
  ⟨#[key], fun obj => Hydra.Config.optField obj key⟩

/-- Decode an optional field falling back to `default` when absent, and record `key`. -/
def fieldD {α : Type} [FromJson α] (key : String) (default : α) : SchemaObj α :=
  ⟨#[key], fun obj => Hydra.Config.fieldD obj key default⟩

/-- Decode a required numeric TCP port field in `1..65535` and record `key`. -/
def portField (key : String) (label : String := key) : SchemaObj UInt16 :=
  ⟨#[key], fun obj => Hydra.Config.portField obj key label⟩

/-- Validate a parsed JSON object against `schema`, rejecting keys not recorded in `schema.keys`. -/
def checkObj {α : Type} (schema : SchemaObj α) (obj : JsonObj)
    (formatKey : String → String := fun key => s!"unexpected field '{key}'")
    (allowNull : Bool := true) : Validate String α :=
  checkFields obj schema.keys formatKey allowNull *> schema.run obj

/-- Parse `json` as an object, reject keys not recorded in `schema.keys`, and decode `α`. -/
def decode {α : Type} (schema : SchemaObj α) (json : Json)
    (formatKey : String → String := fun key => s!"unexpected field '{key}'")
    (allowNull : Bool := true) (sep : String := "; ") : Except String α :=
  decodeObj json (fun obj => schema.checkObj obj formatKey allowNull) sep

end SchemaObj

/-- Maximum positive signed 64-bit integer (`2^63 - 1`). -/
def maxSignedInt64 : Nat := 9223372036854775807

/-- Parse a canonical decimal TCP port in `1..65535`. -/
def parsePort (portText : String) (label : String := "address") : Except String UInt16 := do
  let some port := portText.toNat? | throw s!"invalid {label} port"
  unless toString port == portText && 0 < port && port < UInt16.size do
    throw s!"invalid {label} port"
  return port.toUInt16

/-- Parse `host:port` or `[ipv6]:port` with non-control host and canonical port in `1..65535`. -/
def parseHostPort (raw : String) (label : String := "address") : Except String (String × UInt16) := do
  let (host, portText) ←
    if raw.startsWith "[" then
      match raw.splitOn "]:" with
      | [bracketed, p] =>
        match bracketed.dropPrefix? "[" with
        | some rest =>
          let h := rest.copy
          if h.isEmpty || !h.contains ':' || h.contains '[' || h.contains ']' then
            throw s!"invalid {label} host"
          pure (h, p)
        | none => throw s!"invalid {label}"
      | _ => throw s!"invalid {label}"
    else
      match raw.splitOn ":" with
      | [h, p] =>
        if h.contains '[' || h.contains ']' then throw s!"invalid {label} host"
        pure (h, p)
      | _ => throw s!"invalid {label}"
  if host.isEmpty || host.toList.any (fun c => c.toNat ≤ 32 || (127 ≤ c.toNat && c.toNat ≤ 159)) then
    throw s!"invalid {label} host"
  return (host, ← parsePort portText label)

/-- Effectful configuration reader with typed failure. -/
abbrev ConfigT (cfg : Type u) (ε : Type u) (m : Type u → Type v) :=
  ReaderT cfg (ExceptT ε m)

/-- Pure configuration reader with typed failure. -/
abbrev ConfigM (cfg : Type u) (ε : Type u) :=
  ReaderT cfg (Except ε)

/-- Run a `ConfigT` computation against a parsed configuration. -/
def runConfigT {cfg : Type u} {ε : Type u} {m : Type u → Type v} {α : Type u}
    (action : ConfigT cfg ε m α) (config : cfg) : m (Except ε α) :=
  (action.run config).run

/-- Run a pure `ConfigM` computation against a parsed configuration. -/
def runConfig {cfg : Type u} {ε : Type u} {α : Type u}
    (action : ConfigM cfg ε α) (config : cfg) : Except ε α :=
  action.run config

/-- Run a `ConfigT cfg String IO` computation, lifting failures to `IO.userError`. -/
def runConfigIO {cfg : Type} {α : Type}
    (action : ConfigT cfg String IO α) (config : cfg) : IO α := do
  IO.ofExcept (← (action.run config).run)

/-- Lift an `Except` into `ExceptT`. -/
def liftExcept {ε : Type u} {m : Type u → Type v} [Pure m] {α : Type u}
    (e : Except ε α) : ExceptT ε m α :=
  ExceptT.mk (pure e)

/-- Lift a `Validate` result into `ExceptT` by rendering any errors. -/
def fromValidate {ε : Type w} {σ : Type u} {m : Type u → Type v} [Pure m] {α : Type u}
    (render : Array ε → σ) (v : Validate ε α) : ExceptT σ m α :=
  liftExcept (v.toExcept render)

/-- Fail with `err` in `ExceptT` unless `cond` holds. -/
def require {ε : Type} {m : Type → Type v} [Monad m]
    (cond : Bool) (err : ε) : ExceptT ε m Unit :=
  if cond then pure () else throw err

/-- Prefix any string error thrown by `action` with `label`. -/
def withContext {m : Type → Type v} [Functor m] {α : Type}
    (label : String) (action : ExceptT String m α) : ExceptT String m α :=
  ExceptT.mk <| (fun
    | .ok a => .ok a
    | .error err => .error s!"{label}: {err}") <$> action.run

/-- Whether `path` is absolute, NUL-free, and (unless `allowNewlines` is `true`)
free of CR/LF characters. -/
def isSafeAbsolutePath (path : System.FilePath) (allowNewlines : Bool := true) : Bool :=
  let text := path.toString
  path.isAbsolute && !text.contains '\x00' &&
    (allowNewlines || (!text.contains '\n' && !text.contains '\r'))

/-- Validate that `path` satisfies `isSafeAbsolutePath`. -/
def Validate.absolutePath (path : System.FilePath) (label : String := "path")
    (allowNewlines : Bool := true) : Validate String System.FilePath :=
  Validate.ensure (isSafeAbsolutePath path allowNewlines) s!"invalid {label}" path

/-- Validate that every `(label, path)` entry satisfies `isSafeAbsolutePath`,
accumulating failures across all invalid entries. -/
def checkAbsolutePaths (paths : Array (String × System.FilePath))
    (allowNewlines : Bool := true) : Validate String Unit :=
  Validate.traverse (fun (label, path) => Validate.absolutePath path label allowNewlines) paths *>
    .ok ()

/-- Decode a value and require its canonical re-encoding via `encode` to equal `raw`. -/
def decodeCanonical {α β : Type} [BEq α] (decode : α → Except String β) (encode : β → α)
    (raw : α) (message : String := "noncanonical encoding") : Except String β := do
  let value ← decode raw
  unless encode value == raw do throw message
  return value

namespace SchemaObj

/-- Decode a required nested JSON object field using `schema`, rejecting unknown
keys inside the nested object and prefixing errors with `key`. -/
def nestedObj {α : Type} (key : String) (schema : SchemaObj α)
    (formatKey : String → String := fun k => s!"unexpected field '{k}'")
    (allowNull : Bool := true) : SchemaObj α :=
  fieldWith key fun raw =>
    match raw.getObj? with
    | .ok obj => schema.checkObj obj formatKey allowNull
    | .error err => .fail err

/-- Decode a required field via `FromJson`, rejecting `null` and requiring its
canonical JSON re-encoding (`toJson value == raw`) to match the input value. -/
def canonicalField {α : Type} [FromJson α] [ToJson α] (key : String)
    (message : String := "noncanonical encoding") : SchemaObj α :=
  fieldWith key fun raw =>
    if raw.isNull then .fail "null is not allowed"
    else
      Validate.ofExcept <|
        Hydra.Config.decodeCanonical (fromJson? (α := α)) toJson raw message

/-- Decode an optional field (`none` when absent; explicit `null` is rejected)
via `FromJson`, requiring canonical JSON re-encoding (`toJson value == raw`)
when present. -/
def optCanonicalField {α : Type} [FromJson α] [ToJson α] (key : String)
    (message : String := "noncanonical encoding") : SchemaObj (Option α) :=
  ⟨#[key], fun obj =>
    match obj.get? key with
    | none => .ok none
    | some raw =>
      if raw.isNull then .fail s!"{key}: null is not allowed"
      else
        (some <$> Validate.ofExcept
          (Hydra.Config.decodeCanonical (fromJson? (α := α)) toJson raw message)).mapErrors
          fun err => s!"{key}: {err}"⟩

end SchemaObj

/-! Helpers for discriminated JSON object envelopes (`{ "<tagKey>": "<tag>", ... }`). -/
namespace TaggedJson

/-- Construct a JSON object carrying `tagKey : tag` followed by `fields`,
filtering any duplicate `tagKey` entry from `fields` so the discriminator cannot be overridden. -/
def mk (tag : String) (fields : List (String × Json) := [])
    (tagKey : String := "type") : Json :=
  Json.mkObj ((tagKey, Json.str tag) :: fields.filter (·.1 != tagKey))

/-- Decode the string discriminator field at `tagKey`. -/
def getTag (obj : JsonObj) (tagKey : String := "type") : Except String String :=
  (field (α := String) obj tagKey).toExceptString

/-- Parse `json` as an object, read its discriminator at `tagKey`, and dispatch to `decode`. -/
def matchTag {α : Type} (json : Json) (decode : String → JsonObj → Except String α)
    (tagKey : String := "type") : Except String α := do
  let obj ← json.getObj?
  let tag ← getTag obj tagKey
  decode tag obj

/-- Decode a tagged JSON object, requiring `tagKey` to match `expectedTag` and rejecting
undeclared keys via `schema`. -/
def decodeExact {α : Type} (expectedTag : String) (schema : SchemaObj α) (json : Json)
    (tagKey : String := "type") (allowNull : Bool := true) (sep : String := "; ") :
    Except String α := do
  let obj ← json.getObj?
  let tag ← getTag obj tagKey
  unless tag == expectedTag do
    throw s!"expected {tagKey} '{expectedTag}', got '{tag}'"
  let full : SchemaObj α := SchemaObj.allow #[tagKey] *> schema
  (full.checkObj obj (allowNull := allowNull)).toExceptString sep

end TaggedJson

/-- Parse JSON text and decode it with `FromJson`. -/
def parseJson {α : Type} [FromJson α] (raw : String) : Except String α :=
  (Json.parse raw).bind fromJson?

/-- Parse JSON text and decode it with `FromJson`, lifting errors to `IO.userError`. -/
def parseJsonIO {α : Type} [FromJson α] (raw : String) : IO α :=
  IO.ofExcept (parseJson raw)

/-- Read a file and decode its JSON contents, optionally verifying compact canonical
re-encoding via `ToJson.toJson` and `Json.compress`. -/
def readCanonicalJson {α : Type} [FromJson α] [ToJson α]
    (path : System.FilePath) (label : String := "JSON file")
    (checkCanonical : Bool := true) : IO α := do
  let raw ← IO.FS.readFile path
  let value ← parseJsonIO (α := α) raw
  if checkCanonical then
    unless (toJson value).compress == raw do
      throw (IO.userError s!"noncanonical {label}")
  return value

/-- Sample `n` random bytes and encode them as a compact JSON array of byte integers. -/
def randomByteArrayJson (n : Nat := 16) : IO String := do
  let bytes ← IO.getRandomBytes n.toUSize
  return (toJson (bytes.data.map UInt8.toNat)).compress

end Hydra.Config
