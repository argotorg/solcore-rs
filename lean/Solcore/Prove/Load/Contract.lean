import Solcore.Abi.Keccak256
import Solcore.Prove.Load.Catalog
import Solcore.Prove.Load.Digest

/-! Contract metadata from the SAIL document, beside the semantic program. -/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean (Json)

structure ContractField where
  name : String
  type : TypeSystem.Ty
  /-- The generated function returning the field's storage reference. -/
  ref : Resolved.DeclarationId
  deriving Repr

/-- An entry of the writer's ABI dispatch surface. -/
structure ContractMethod where
  name : String
  function : Resolved.DeclarationId
  selector : String
  signature : String
  payable : Bool
  deriving Repr

/-- A fallback declared by the contract. -/
structure ContractFallback where
  function : Resolved.DeclarationId
  payable : Bool
  deriving Repr, BEq

structure ContractInfo where
  id : Resolved.DeclarationId
  /-- The fully qualified SAIL name. -/
  name : String
  fields : List ContractField
  constructor : Option Resolved.DeclarationId
  deploy : Resolved.DeclarationId
  runtime : Option Resolved.DeclarationId
  methods : List ContractMethod
  fallback : Option ContractFallback
  /-- Direct source functions in the contract, including internal methods. The source
  constructor has its own field above. -/
  sourceFunctions : List (String × Resolved.DeclarationId)
  deriving Repr

def ContractInfo.fieldIndex? (contract : ContractInfo) (name : String) : Option Nat :=
  contract.fields.findIdx? (·.name == name)

def ContractInfo.sourceFunction? (contract : ContractInfo) (name : String) :
    Option Resolved.DeclarationId :=
  contract.sourceFunctions.lookup name

/-- An ABI selector as the writer spells it: `0x` and the first four bytes of the Keccak-256 of
the signature, in lowercase hexadecimal. -/
def selectorOf (signature : String) : String :=
  "0x" ++ Digest.hex ((Abi.V1.Keccak256.hash signature.toUTF8).extract 0 4)

def readContract (catalog : Catalog) (functions : Array Json) (fuel : Nat) (json : Json) :
    D ContractInfo := do
  if let some reason := field? json "refused" then
    refuse s!"refused by the writer: {← ofJson reason.getStr?}"
  let name ← stringField json "name"
  let id ← catalog.id .contract name
  let function := catalog.id .function
  -- Deploy, runtime and constructor are functions of the document; their bodies may be left out.
  let rows ← functions.toList.mapM (stringField · "name")
  let optionalFunction (key : String) := (field? json key).mapM fun value => do
    let entry ← ofJson value.getStr?
    unless rows.contains entry do
      bad s!"its {key} {entry} is no function of the document"
    function entry
  let fields ← (← arrayField json "fields").toList.mapM fun entry => do
    return { name := ← stringField entry "name"
             type := ← readType catalog (variablesOf id 0) fuel (← field entry "ty")
             ref := ← function (← stringField entry "ref") : ContractField }
  let methods ← (← arrayField json "methods").toList.mapM fun entry => do
    let signature ← stringField entry "signature"
    let selector ← stringField entry "selector"
    unless selector = selectorOf signature do
      bad s!"the selector of {signature} is {selectorOf signature}, not {selector}"
    return { name := ← stringField entry "name"
             function := ← function (← stringField entry "function")
             selector, signature
             payable := ← boolField entry "payable" : ContractMethod }
  let selectors := methods.map (·.selector)
  if let some twice := selectors.find? fun selector => selectors.count selector > 1 then
    bad s!"two of its methods have the selector {twice}"
  let fieldNames := fields.map (·.name)
  if let some twice := fieldNames.find? fun field => fieldNames.count field > 1 then
    bad s!"two of its fields are named {twice}"
  let fallback ← (field? json "fallback").mapM fun entry => do
    unless entry.getObj?.isOk do
      bad "fallback must be an object with function and payable fields"
    return { function := ← function (← stringField entry "function")
             payable := ← boolField entry "payable" : ContractFallback }
  let constructor ← optionalFunction "constructor"
  let modulePath := (((name.splitOn ":").getLastD name).splitOn ".").dropLast
  let sourceFunctions ← functions.toList.filterMapM fun entry => do
    let full ← stringField entry "name"
    let some member := full.dropPrefix? (name ++ ".") | return none
    let some origin := (field? entry "origin").bind (field? · "source") | return none
    let sourceModule := (origin.getObjValAs? (List String) "module").toOption
    if member.contains '.' || sourceModule != some modulePath then
      return none
    let some signature := catalog.functions[full]? | return none
    if some signature.id = constructor then return none
    return some (member.toString, signature.id)
  return { id, name, fields, constructor, methods, fallback, sourceFunctions
           deploy := ← (← optionalFunction "deploy").getDM (bad "it has no deploy function")
           runtime := ← optionalFunction "runtime" }

end Solcore.Prove.Load
