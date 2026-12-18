pragma solcore; pragma no-patterson-condition R, Size;
enum Wrap<a> { Wrap(a) }
trait Q<a> {}
trait Size<a> {}
trait R<a> {}
impl<a> R<a> {}
impl Q<word> {}
default impl<a> Size<a> where a: R {}
default impl<a> Size<Wrap<a>> where a: Q {}
trait B<a> where a: Size {}
impl<a> B<Wrap<a>> {}
function entry() returns (word) { return 1; }
