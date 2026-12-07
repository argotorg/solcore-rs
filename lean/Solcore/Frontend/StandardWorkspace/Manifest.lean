namespace Solcore.Frontend.StandardWorkspace

/-- Relative module paths and SHA-256 of the shipped full-source standard library. -/
def manifest : List (String × String) :=
  [("ABIGeneric.sol",
     "4f1434a2744d36b8ae111c22e00dff6e00838ef3737b3c9a83ad8aa906d4796c"),
   ("Generic.sol",
     "bfe53017fbbf8d15a6983c0915b7d8cd0d458c5340209d18429a402bedb9b3eb"),
   ("StorageGeneric.sol",
     "c9a329022e3b96abb8ced4e37674b203f6fd34c35acb5b3b5acc827b47706090"),
   ("dispatch.sol",
     "74a34cb5c156e67f1abab75f0d112af7c7daa37f692523dd1aa18b10cfe65129"),
   ("eip712.sol",
     "5c561c79b81033aeb0c4139f08d3de9939ac6f8ae1e637c5b46c9ad9970a6a23"),
   ("eip7951.sol",
     "c208865c0e27d17d3594987f7e6a53fc763a1aabd103c6f9b3db534de1cc73f2"),
   ("opcodes.sol",
     "43ed90864ededdb832165004960ba11039750465c08498c634716bf5472c4102"),
   ("signed.sol",
     "81c7e7c95380732f90b349cf6a7615645924d158d0334f7ea8ca42836f8440f3"),
   ("std.sol",
     "56341c1fb1db2e5f792b930f64ba004eefdd83e61b3dcd582c5aab8f08b761f3"),
   ("unchecked/signed.sol",
     "a43840dfeb4574ab21b8f722478d30057a9e552f8eb87fb4a09f5452e9ce16c2"),
   ("unchecked/unsigned.sol",
     "6a254be4325b89e33ebe743295954674efa1b9c44f1fcbffccb9490cdd133426"),
   ("unsigned.sol",
     "7906fba26921a4ad759a65a411098f8a65eb83e59d6d85ecc625432132e0a712")]

end Solcore.Frontend.StandardWorkspace
