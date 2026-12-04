import Solcore.Prove.Load.Test.Main
import Solcore.Prove.Tactic

/-! The two mapping lookups and the five prefixes of the allowance field layout. -/
namespace Solcore.Prove.Tactic.ERC20
open Frontend SourceInference SourceSemantics Dynamic Eval

def discharge (sig : ProgramImplementationSignature) (types : List TypeSystem.Ty)
    (children : List TraitEvidence) : TraitEvidence :=
  .implementation (sig.head.applyParameters (sig.parameters.zip types)) (.declaration sig.id) children

def evidenceDictionary (entries : List TraitEvidence) : EvidenceEnvironment :=
  entries.map fun e => (e.goal, e)

set_option quotPrecheck false
local notation "Addr" => TypeSystem.Ty.nominal Sol.Std.std.address.id []
local notation "Uint" => TypeSystem.Ty.nominal Sol.Std.std.uint256.id []
local notation "Stored(" t ")" => TypeSystem.Ty.nominal Sol.Std.std.storage.id [t]
local notation "Mapping(" k "," v ")" => TypeSystem.Ty.nominal Sol.Std.std.mapping.id [k,v]

local notation "Balances" => Mapping(Addr, Uint)
local notation "Allowances" => Mapping(Addr, Balances)
local notation "Fields1" => TypeSystem.Ty.product Balances .unit
local notation "Fields2" => TypeSystem.Ty.product Uint Fields1
local notation "Fields3" => TypeSystem.Ty.product Uint Fields2
local notation "Fields4" => TypeSystem.Ty.product Addr Fields3

local notation "addressRep" => discharge Sol.Std.std.«impl#Typedef<address,word>».signature [] []
local notation "lookupInner" => discharge Sol.Std.std.«impl#LValueIdxAccess<(storage(mapping($0,$1)),$0),storage($1)>».signature [Addr, Uint] [addressRep]
local notation "lookupOuter" => discharge Sol.Std.std.«impl#LValueIdxAccess<(storage(mapping($0,$1)),$0),storage($1)>».signature [Addr, Balances] [addressRep]
local notation "sizeWord" => discharge Sol.Std.std.«impl#StorageSize<word>».signature [] []
local notation "sizeAddress" => discharge Sol.Std.std.«impl#StorageSize<address>».signature [] []
local notation "sizeUint" => discharge Sol.Std.std.«impl#StorageSize<uint256>».signature [] []
local notation "sizeMap" => discharge Sol.Std.std.«impl#StorageSize<mapping($0,$1)>».signature [Addr, Uint] []
local notation "sizeUnit" => discharge Sol.Std.std.«impl#StorageSize<()>».signature [] []
local notation "sizePair1" => discharge Sol.Std.std.«impl#StorageSize<($0,$1)>».signature [Balances, .unit] [sizeMap, sizeUnit]
local notation "sizePair2" => discharge Sol.Std.std.«impl#StorageSize<($0,$1)>».signature [Uint, Fields1] [sizeUint, sizePair1]
local notation "sizePair3" => discharge Sol.Std.std.«impl#StorageSize<($0,$1)>».signature [Uint, Fields2] [sizeUint, sizePair2]
local notation "sizePair4" => discharge Sol.Std.std.«impl#StorageSize<($0,$1)>».signature [Addr, Fields3] [sizeAddress, sizePair3]
solcore_prepare Sol.Main.main.caller.signature as Caller
solcore_prepare Sol.Std.opcodes.add.signature as Add
solcore_prepare Sol.Std.opcodes.mstore.signature as Mstore
solcore_prepare Sol.Std.opcodes.keccak256.signature as Keccak
solcore_prepare Sol.Std.opcodes.sstore.signature as Sstore

solcore_prepare Sol.Std.std.«impl#StorageSize<()>».size.definition as SizeUnit
solcore_prepare Sol.Std.std.«impl#StorageSize<word>».size.definition as SizeWord
solcore_prepare Sol.Std.std.«impl#StorageSize<address>».size.definition as SizeAddress
solcore_prepare Sol.Std.std.«impl#StorageSize<uint256>».size.definition as SizeUint
solcore_prepare Sol.Std.std.«impl#StorageSize<mapping($0,$1)>».size.definition as SizeMap at [Addr, Uint]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as Size1 at [Balances, .unit]
  with evidenceDictionary [sizeMap, sizeUnit]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as Size2 at [Uint, Fields1]
  with evidenceDictionary [sizeUint, sizePair1]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as Size3 at [Uint, Fields2]
  with evidenceDictionary [sizeUint, sizePair2]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as Size4 at [Addr, Fields3]
  with evidenceDictionary [sizeAddress, sizePair3]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as Size5 at [.word, Fields4]
  with evidenceDictionary [sizeWord, sizePair4]
solcore_prepare Sol.Std.std.addWord.definition as AddWord
solcore_prepare Sol.Std.std.«impl#Add<word>».add.definition as PlusWord
solcore_prepare Sol.Main.main.MiniERC20.allowance.ref.definition as Allowance

solcore_prepare Sol.Std.std.«impl#Typedef<address,word>».rep.definition as RepAddress
solcore_prepare Sol.Std.std.«impl#Typedef<uint256,word>».rep.definition as RepUint
solcore_prepare Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition as RepStoredUint at [Uint]
solcore_prepare Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition as RepInnerMap at [Balances]
solcore_prepare Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition as RepOuterMap at [Allowances]
solcore_prepare Sol.Std.std.hash2.definition as Hash2
solcore_prepare Sol.Std.std.«impl#LValueIdxAccess<(storage(mapping($0,$1)),$0),storage($1)>».lookup.definition as LookupInner at [Addr, Uint]
  with evidenceDictionary [addressRep]
solcore_prepare Sol.Std.std.«impl#LValueIdxAccess<(storage(mapping($0,$1)),$0),storage($1)>».lookup.definition as LookupOuter at [Addr, Balances]
  with evidenceDictionary [addressRep]
solcore_prepare Sol.Std.std.lidx.definition as IndexInner at [Stored(Balances), Addr, Stored(Uint)]
  with evidenceDictionary [lookupInner]
solcore_prepare Sol.Std.std.lidx.definition as IndexOuter at [Stored(Allowances), Addr, Stored(Balances)]
  with evidenceDictionary [lookupOuter]

solcore_prepare Sol.Std.std.«impl#StorageType<word>».store.definition as StoreTypeWord
solcore_prepare Sol.Std.std.«impl#StorageType<uint256>».store.definition as StoreTypeUint
solcore_prepare Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».store.definition as StoreUint
solcore_prepare Sol.Main.main.MiniERC20.approve.definition as Approve

end Solcore.Prove.Tactic.ERC20
