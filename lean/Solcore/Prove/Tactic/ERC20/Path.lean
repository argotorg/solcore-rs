import Solcore.Prove.Tactic.ERC20.Assembly

/-! Additional std instantiations and field accessors used by mint and transferFrom. -/
namespace Solcore.Prove.Tactic.ERC20
open Frontend SourceInference SourceSemantics Dynamic Eval

set_option quotPrecheck false
local notation "Addr" => TypeSystem.Ty.nominal Sol.Std.std.address.id []
local notation "Uint" => TypeSystem.Ty.nominal Sol.Std.std.uint256.id []
local notation "Stored(" t ")" => TypeSystem.Ty.nominal Sol.Std.std.storage.id [t]

local notation "sizeWord" => discharge Sol.Std.std.«impl#StorageSize<word>».signature [] []
local notation "sizeAddress" => discharge Sol.Std.std.«impl#StorageSize<address>».signature [] []
local notation "sizeUint" => discharge Sol.Std.std.«impl#StorageSize<uint256>».signature [] []
local notation "sizeUnit" => discharge Sol.Std.std.«impl#StorageSize<()>».signature [] []
local notation "sizeU" =>
  discharge Sol.Std.std.«impl#StorageSize<($0,$1)>».signature [Uint, .unit] [sizeUint, sizeUnit]
local notation "sizeUU" =>
  discharge Sol.Std.std.«impl#StorageSize<($0,$1)>».signature [Uint, (.product Uint .unit)] [sizeUint, sizeU]
local notation "sizeAUU" =>
  discharge Sol.Std.std.«impl#StorageSize<($0,$1)>».signature [Addr, (.product Uint (.product Uint .unit))] [sizeAddress, sizeUU]
local notation "addUint" => discharge Sol.Std.std.«impl#Add<uint256>».signature [] []
local notation "subUint" => discharge Sol.Std.std.«impl#Sub<uint256>».signature [] []
local notation "boundedUint" => discharge Sol.Std.std.«impl#Bounded<uint256>».signature [] []
local notation "eqUint" => discharge Sol.Std.std.«impl#Eq<uint256>».signature [] []
local notation "ordUint" => discharge Sol.Std.std.«impl#Ord<uint256>».signature [] [eqUint]
local notation "typedefUint" => discharge Sol.Std.std.«impl#Typedef<uint256,word>».signature [] []
-- Dispatch supplies the trait superclasses, the written impl premises and their superclass evidence.
local notation "numSupers" => [addUint, subUint, boundedUint, eqUint, ordUint, typedefUint]
local notation "canStoreUint" => discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] []
local notation "sizeAU" =>
  discharge Sol.Std.std.«impl#StorageSize<($0,$1)>».signature [Addr, (.product Uint .unit)] [sizeAddress, sizeU]
local notation "eqWord" => discharge Sol.Std.std.«impl#Eq<word>».signature [] []
local notation "eqAddress" => discharge Sol.Std.std.«impl#Eq<address>».signature [] []

solcore_prepare Sol.Main.main.MiniERC20.balances.ref.definition as Balances
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as BalancesSize
  at [.word, (.product Addr (.product Uint (.product Uint .unit)))]
  with evidenceDictionary [sizeWord, sizeAUU]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as SizeAddressUintUint
  at [Addr, (.product Uint (.product Uint .unit))]
  with evidenceDictionary [sizeAddress, sizeUU]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as SizeUintUint
  at [Uint, (.product Uint .unit)]
  with evidenceDictionary [sizeUint, sizeU]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as UintUnitSize at [Uint, .unit]
  with evidenceDictionary [sizeUint, sizeUnit]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(address),address>».load.definition as LoadAddress
solcore_prepare Sol.Std.std.«impl#StorageType<address>».load.definition as TypeLoadAddress
solcore_prepare Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition as RepStorageAddress at [Addr]
solcore_prepare Sol.Main.main.MiniERC20.owner.ref.definition as Owner
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as WordUnitSize at [.word, .unit]
  with evidenceDictionary [sizeWord, sizeUnit]
solcore_prepare Sol.Std.std.«impl#Num<$0>».add.definition as NumAdd at [Uint]
  with evidenceDictionary (numSupers ++ numSupers ++ numSupers)
solcore_prepare Sol.Std.std.«impl#Add<uint256>».add.definition as UintAdd
solcore_prepare Sol.Std.std.«impl#Typedef<uint256,word>».abs.definition as UintAbs
solcore_prepare Sol.Std.std.uAddChecked.definition as CheckedAdd
solcore_prepare Sol.Std.std.panic.definition as Panic
solcore_prepare Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».load.definition as LoadUint
solcore_prepare Sol.Std.std.«impl#StorageType<uint256>».load.definition as TypeLoadUint
solcore_prepare Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignUint at [Stored(Uint), Uint]
  with evidenceDictionary [canStoreUint]
solcore_prepare Sol.Main.main.MiniERC20.totalSupply.ref.definition as Supply
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as SupplySize
  at [.word, (.product Addr (.product Uint .unit))]
  with evidenceDictionary [sizeWord, sizeAU]
solcore_prepare Sol.Std.std.«impl#StorageSize<($0,$1)>».size.definition as SizeAddressUint
  at [Addr, (.product Uint .unit)]
  with evidenceDictionary [sizeAddress, sizeU]
solcore_prepare Sol.Main.main.myrequire.definition as Require
solcore_prepare Sol.Std.std.ge.definition as Ge at [Uint]
  with evidenceDictionary [ordUint, eqUint]
solcore_prepare Sol.Std.std.le.definition as Le at [Uint]
  with evidenceDictionary [ordUint, eqUint]
solcore_prepare Sol.Std.std.«impl#Ord<uint256>».gt.definition as UintGt
  with evidenceDictionary [eqUint, eqUint]
solcore_prepare Sol.Std.std.«impl#Ord<word>».gt.definition as WordGt
  with evidenceDictionary [eqWord, eqWord]
solcore_prepare Sol.Std.std.gtWord.definition as GtWord
solcore_prepare Sol.Std.std.ne.definition as NeAddress at [Addr]
  with evidenceDictionary [eqAddress]
solcore_prepare Sol.Std.std.«impl#Eq<address>».eq.definition as AddressEq
solcore_prepare Sol.Std.std.«impl#Eq<word>».eq.definition as WordEq
solcore_prepare Sol.Std.std.eqWord.definition as EqWord
solcore_prepare Sol.Std.std.ne.definition as NeUint at [Uint]
  with evidenceDictionary [eqUint]
solcore_prepare Sol.Std.std.«impl#Eq<uint256>».eq.definition as UintEq
solcore_prepare Sol.Std.std.«impl#Num<$0>».maxVal.definition as NumMax at [Uint]
  with evidenceDictionary (numSupers ++ numSupers ++ numSupers)
solcore_prepare Sol.Std.std.«impl#Bounded<uint256>».maxVal.definition as UintMax
solcore_prepare Sol.Std.std.«impl#Sub<uint256>».sub.definition as UintSub
solcore_prepare Sol.Std.std.uSubChecked.definition as CheckedSub

end Solcore.Prove.Tactic.ERC20
