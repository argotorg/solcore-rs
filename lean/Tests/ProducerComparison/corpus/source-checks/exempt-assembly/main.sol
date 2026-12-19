pragma solcore;
enum Marker { Here }
function unitRead() { let u: (); assembly { pop(u) } }
function markerRead() { let m: Marker; assembly { pop(m) } }
