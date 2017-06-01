確認エージェントのアクセスログについて
=======

アクセスログ
----------

  出力先をどっかの設定で持つ。

  127.0.0.1 Jul 14 10:49:17 "GET /test/collapsed HTTP/1.1" 404

  のように出力する。

  request body/response bodyも出力すんのか？
  request/responseで別ファイルにする？

  :
確認エージェントのログについて
=======

syslog
----------

  ファシリティに local0 を使用する。
  プログラム識別子は TRM とする。

  その場合、デフォルトのsyslogdの設定において、

  /var/log/messagesに

  Jul 14 10:49:17 localhost journal: TRM[7906]: message test1
  Jul 14 10:49:17 localhost journal: TRM[7906]: message test2

  のように出力される。

syslog単体では、どのエラーレベルで出力されたかは分からないので、
必要であるならば、メッセージ部分に含める必要がある。

  ログ出力契機
  |info   |  Daemon開始／終了          |
  |       |  コマンド(機能)開始／終了  |
  |       |  コマンド(機能)入力内容    |
  |       |  コマンド(機能)出力内容    |
  |warning|  通信タイムアウト          |
  |err    |  TRMlib呼び出しエラー終了  |
  |crit   |  システムコールエラー      |
  |       |  TRMlib設定エラー          |
  |debug  |  開発時に使用              |
D3js 小ネタ
=======

セレクション
----------
 jQueryの$関数と同じ。
 d3.select("#hoge") で、 属性 id="hoge"のDOMが取得出来る。
 任意のcssセレクタが使用出来るはず。
 基本的にはこれだけで、兄弟や親を取得するような便利関数はない。

appendとinsert
----------

  d3jsは要素を追加するのに、appendとinsertがある。

  * append は引数に指定した要素の中の一番最後に追加
  * insertは、第一引数に追加する要素、第二引数に、セレクタを指定し、そのセレクタ要素の直前に挿入する。
   * 第二引数を省略した場合は、appendと同じ動作。

    d3.select("#hoge").append("span");
    d3.select("#hoge").insert("span", "div");



  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
Git 小ネタ
=======

ブランチ
----------
 なんか修正があったらブランチ切る。

    $ git checkout -b bug-fix-1024 

 みたいな

 修正が済んだら commit そして本体にマージ

    $ git add targetfile;  git commit -m "コミットメッセージ"

    $ git checkout master
    $ git merge --no-ff bug-fix-1024
    $ git commit -m ...

 マージは元になったブランチだけでなく、他のブランチに対しても行なうことが出来る。

    $ git checkout develop
    $ git merge --no-ff bug-fix-1024
    $ git commit -m ...

 コンフリクトが発生しやすいので、そのへんは努力と根性で乗り切る。

 不要になったブランチは消す
  
    $ git branch -d bug-fix-1024

 毎回これやんのが面倒な気もするので、git-flowとか入れてしまうのもよい
 ブランチ名が固定化されるけど、まあ納得感ある。
 しかしwindowsに入れるのは面倒くさいらしい。cygwinですらパッケージが用意されとらん…
  (インストールガイドはある)

### ローカルで作成したブランチをremoteにpush

    $ git branch develop
    $ git push origin develop

### 毎回、--no-ffとかつけるの面倒臭い。

 以下の設定をしておくと、ローカル同士のmergeでは常に、--no-ffが付与された状態で行なわれ、
 remoteからのpullでは、付与されずにfast-foward(-ff)でマージされる。

    $ git config --global --add merge.ff false
    $ git config --global --add pull.ff only

### そもそも --no-ffってなによ？
   --no-ffを付与しないでmergeする(デフォルトの動作)と、基本的には、単に現在のcommitにmasterを持ってくるため、どこのブランチからマージされたかという情報がなくなる。
   http://www.backlog.jp/git-guide/stepup/stepup1_4.html
   --no-ffを付与して行なうと、何のブランチで修正されたか、という情報が残るので目出度い。

   そのログ情報は、

    $ git log --first-parent

   で取り出す。

### 結論

   全てのコミットに名前を付けることあっ非現実的であり、コミットではなく、ブランチ単位で
   ログを残していくことには一定の合理性がある。

   http://www.slideshare.net/ktateish/git-50889105


   いつ、rebaseなどを用いて、コミットを綺麗にするかについては、議論が存在する。
http://japan.blogs.atlassian.com/2013/11/git-team-workflows-merge-or-rebase/
https://yakst.com/ja/posts/18

   しかし、pullを基本fast forwardで行なうことが望ましいように、
   pull --rebase
   を使用して、remoteからfetchすることが望ましいような気もする。
   http://kray.jp/blog/git-pull-rebase/

  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
Gitの取消
=======

ローカルの編集の取消
----------

  $ git checkout ファイル名

addの取り消し
----------

  $ git reset ファイル名
  普通の変更済に戻す。


commitの取り消し
----------
  $ git reset --soft HEAD^
  直前のcommitを取り消し。ファイルはそのまま。

  $ git revert コミット名
  指定したコミットを元に戻す新しいcommitを作成する。

  $ git commit --amend
  直前のコミットを無効にして、新たなコミットを作る



  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
Haskell
=======

入門
----------

## 型の書き方例

>  main :: IO ()
>

  識別子 :: 型名
  識別子 :: モナド型 型名



## 型のいろいろ
  String 文字列型
  () ユニット型
  [String] 文字列のリスト型
  Int Integer Float Double  数値型
  [Integer] 整数のリスト型

## 演算子の優先順位
| 演算子          |優先順位|結合性|説明|
|:---------||||
|.|9|右|関数合成|
|!!|9|左|リストのインデクスによるアクセス|
|^,^^,\*\*|8|右|べき乗|
|\*,/|7|左|乗算 除算|
|+,-|6|左|加算 減算|
|:|5|右|cons リスト構築|
|++|5|右|append リスト結合|
|elem, notElem|4|左|リストの要素検証|
|==, /=, <, <=, >=, >|4|左|比較|
|&&|3|右|論理積|
|&#x7C;&#x7C; |2|右|論理和|
|>>, >>=|1|左|モナド束縛(次の関数に値を渡す？)|
|=<<|1|右|逆モナド束縛(上記と同じで引数が逆)|
|$|0|右|中間値適用|


  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
HTML5小ネタ集
=======

### 任意のデータをまるで外部サーバへのリンクがあるかのようにアクセスさせる方法
----------
    var url = window.URL;
    var blob = new Blob(任意データ or 音声データ or canvas画像データ, option)
            // blobデータはmime typeをオプションで指定しておく。
            // { type: "text/html"} or { type: "audio/wav"} や {type: "image/jpeg"} など
    var blobURL = url.createObjectURL(blob);

    var a = document.createElement('a');
    a.href = blobURL;

### 任意のデータを任意の名前でダウンロードさせる方法。
--------------
    var url = window.URL;
    var blob = new Blob(任意データ or 音声データ or canvas画像データ)
    var blobURL = url.createObjectURL(blob);

    var a = document.createElement('a');
    a.download = 任意の名前
    a.href = blobURL;

### ローカルにあるファイルをHTML5 FileAPIで読み込む
----------------

参考url http://www.html5rocks.com/ja/tutorials/file/dndfiles/
https://developer.mozilla.org/ja/docs/Web/API/FileReader

file inputに対して、onchangeハンドラをつける。
上記ハンドラ内で以下のようにさせる。

    var fileInputHandle = function (e) {
        var files = e.target.files;  // 複数選択されるのでファイルは複数になる。
        if (files[0]) {
            var f = files[0];
            if (!f.type.match("audio/.*")) {   // fileのmime typeが設定されている。
                alert("音声ファイルではありません");
                return ;
            }
            var reader = new FileReader();
            reader.onload = function (e) {
                // e.target.result に 読み込まれたファイルの内容が格納されている。
            };
            reader.readAsDataURL(f); // textファイルとして読み込み。読み込み結果(e.targer.result)はstringになる。
                                     // バイナリならば、base64エンコードされる
            // reader.readAsArrayBuffer(f); // バイナリのまま読み込み。読み込み結果はArrayBufferになる。
        }
    };

### cssで中央よせ or 横並び

    div.holder{
        display: flex;
        align-items: center;
    }

参考url
http://yoshiko-pg.github.io/slides/20151215-scripty/
http://scene-live.com/page.php?page=59

IE9? 何それ。知らん。



  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
### JS

 * [jsでマルチメディアデータを扱う](multimedia-js.md)
 * [jsで録音](record-js.md)
 * [jsで音声データ再生](wavplay-js.md)
 * [spectrogramjs](spectrogram-js.md)
 * [Promiseを使った非同期処理](promise-js.md)
 * [d3.js小ネタ](d3js.md)

-------
### Python
 * [Pythonのデータ構造](python-basic.md)
 * [Pythonのオブジェクト](python-object.md)
 * [NumPy](python_numpy.md)
-------
 * [html5小ネタ](html5.md)
 * [gitについて](git.md)
 * [git cancel小ネタ](git_cancel.md)
WebRTC
--------
 HTML5で策定された音やビデオを扱うためのjavascript api

 ここに[日本語訳](http://g200kg.github.io/web-audio-api-ja/)がある

# MY Wiki

[Home](index.md)
[sandbox](sandbox.md)
[テンプレート](template.md)
[markdown記法](Markdown.pdf)

[git repogitory](http://172.24.0.1:8080/VoiceRex2016)
Promiseを使った非同期処理
=======

逐次処理
----------
Promiseオブジェクトは、thenとcatchメソッドを持つオブジェクト。

使うときは、Promiseオブジェクトを返す関数を作って使うのがよくあるパターン。
Primiseを返す関数をthenメソッドで繋いでいけば、逐次処理っぽく書ける。


以下例。
```javascript
var p1 = function() {
  console.log("p1");
  const promise = new Promise((resolve, reject) => {
    resolve("OK");
  });
  return promise;
};
var p2 = function() {
  console.log("p2");
  const promise = new Promise((resolve, reject) => {
    throw new Error("HGOE");
  });
  return promise
};
p1()
  .then((ret) => { console.log(ret); return p2();})  // ここも実行される
  .catch((err) => {console.log(err);}); // ここが実行される

p2()
  .then((ret) => { console.log(ret); return p1();})  // ここは実行されないらしい
  .catch((err) => {console.log(err);}); // ここが実行される

// 上記3列の2組は、シーケンシャルに実行される保証はない。
// シーケンシャルに実行してほしくば、thenチェーンを組むほかない。
```

Async/Await
----------
単に、Promiseオブジェクトを使うだけでは、正直、async.waterfallやasync.parallelのようなライブラリで出来ることと大差ない。というか、コーディング量も増えるだけで特にメリットない。

しかし、Promiseと同時に導入された、async/awaitキーワードを使用すると、
完全に(見た目は)同期的のように書くことが可能になる。


```javascript
  const make_frame = function(selector, url) {
    const promise = new Promise((resolve, reject) => {
      var frame = {};
      var iframe = d3.select(selector).append("iframe");

      iframe.node().addEventListener("load", function() {
        frame.iframe = iframe;
        frame.content = d3.select(iframe.node().contentWindow.document).select('body');
        resolve(frame);
      });

      iframe.node().src = url;

    });
    return promise;
  };

  /** functionキーワードの前に、asyncキーワードを付与する */
  var init = async function() {
    /** Promiseオブジェクトを返す関数実行の前に、awaitキーワードを付与する。 */
    var f = await make_frame("#hoge", "frame.html");  // thenで受けとる結果を代入形式で書ける。
    console.log(f);
  }
  $(function() {
    init();
  });
```
これは、同期的に生成していたオブジェクトを非同期に生成しなければならなくなったようなときに、
特に有効であると思われる。

promise内での例外とかcatchメソッドがどこに行くかは不明。

  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
NumPy
=======


概要
----------
pythonの行列ベクトル数値計算ライブラリ
pythonのコンテナエミュレーションとか言う機能で全然別の言語みたいになってる。
ここまでする意味があるのかどうか好みが分かれる。(私は好かん)
  
ベクトル、行列演算
----------
###生成
    import numpy as np
    np.array([1,2,3]) # => array(1,2,3)
    np.array([[1,2],[3,4]])
    # => array([[1,2],
    #           [3,4]])
    np.zeros(5) # => array(0.,0.,0.,0.,0)
    np.zeros((2, 3)) 
    # >>> array([[ 0.,  0.,  0.],
                 [ 0.,  0.,  0.]])

    # np.arange([start],stop,[step],[dtype])
    np.arange(1, 10, 0.1)
    # >>> array([1.0, 1.1 ...9.8, 9.9])
    # a-range arrangeではない。rangeだとpythonの素の配列が生成される。

    # np.linspace(start,stop,num=50,endpoint=True,retstop=False,dtype=None)
    np.linspace(-3, 3, 256)
    # >>> array([-3.0, -2.97647059,... , 3.0])
    # >>> len(array([-3.0, -2.97647059,... , 3.0])) ==> 256
    # num個で分割されたnumpy arrayが生成される。

    np.eye(3) 
    # >>> array([[ 1.,  0.,  0.],
                 [ 0.,  1.,  0.],
                 [ 0.,  0.,  1.]])

###演算
    a = np.array([1,2,3])
    a + 2 # => array([3,4,5])
    a * 2 # => array([2,4,6])
    a * a # => array([1,4,9])
    a.dot(a) # => 14

ベクトル、行列同士の \* は要素毎の積。
内積/行列積は、dot関数

    b = np.array([[1,2],[3,4]])
    b + 2 
    # => array([[3,4],
    #           [5,6]])
    b * 2 
    # => array([[2,4],
    #           [6,8]])
    b * b 
    # => array([[1,4],
    #           [9,16]])
    b.dot(b)
    # => array([[7,10],
    #           [15,22]])

転置行列
    b.T
    # => array([[1,3],
                [2,4]])
部分を取り出すことも可能。
    b[0,1] #==> 2
    b[1,0] #==> 3
    a[1:] #==> array([2,3])

部分だけに計算しつつ代入したりも可能
    a[1:] +=2 #==> array([1, 4, 5])

###連結
    a = np.array([1,2,3])
    np.hstack((a, a)) 
    # => array([1,2,3,1,2,3])
    np.vstack((a, a))
    # => array([[1,2,3],
                [1,2,3]])

なんでか引数をタプルで与える必要がある。

確率統計
----------
    a = np.array([1,2,3])
    a.mean() #===> 2 平均
    a.std() # 標準偏差
    a.median() # 最頻値
    a.var() # 分散

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
Pythonの基礎
=======

データ構造
----------

  * リスト(配列)
  * タプル
  * 辞書
  * set

----------
### リスト

    [1,2,3,4]
    ["ABC", "BCD", "zzz"]

### タプル
変更不可。
    a = (1, "ABC")
    b = ("ABC", 2.0, ("abc", 2))
    
    print(a[0]) ## ===>1
    print(b[0]) ## ===>ABC
    print(b[2][1]) ## ===>2

    a[0] = 2 # !エラー!

### 辞書
よくあるやつ。rubyのhash,javaのmap
    d = {'Yamada': 30, 'Suzuki': 40, 'Tanaka': 80}
    print(d['Yamada']) # ===> 30

### set
重複の無いリスト
セット同士の減算、OR、AND、XOR 操作が可能
    a = set(['red', 'blue', 'green'])
    b = set(['yellow', 'green', 'red'])

    print(a | b) # ===> {'blue', 'green', 'red', 'yellow'}
    print(a - b) # ===> {'blue'}
    print(a & b) # ===> {'red', 'green'}
    print(a ^ b) # ===> {'blue', 'yeallow'}

### オブジェクト
残念ながら、jsのようなリテラルはなく、いちいちクラス宣言しなければならないようだ。
    class MyClass(object):
        def __init__(self, age, weight):
            self.age = age
            self.weight = weight
        def eat(self, food):
            print("It's delicious " + food + "!!");

    p = MyClass(15, 50)
    p.eat("curry") # ===> "It's delicious curry!!"


  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
Python Class/Object
=======

隠しメソッド
----------
  
### \_\_new\_\_
----------
  初期化処理その1
  クラス名や、基底クラスを変えることが出来る。あまり使われない。と思う。

### \_\_init\_\_
   通常の初期化処理。C++/Javaのコンストラクタに相当する。
   引数を変えてのオーバーライドやりそうになるけど、そもそもpythonに同名関数引数違いでオーバーライドさせることは出来ないのであった。

### \_\_call\_\_
  インスタンスを関数みたいに振る舞わせることが出来る。
  JavaのFunctionクラスを継承したクラスや、jsのFunctionオブジェクトにみたいに出来る。

### \_\_getitem\_\_
  スライスオブジェクトというオブジェクトだけど[]をつけてリスト/配列のようなアクセスをさせることが可能になる。単一引数じゃなくてもいいところが変だ。

    class MyClass(object):
       ...
        def __getitem__(self, key1, key2):
            return self.data[key1], self.get_option(key2)

    m = MyClass()
    m[1, 2] # ==> (1, "hoge")
    
みたいなことをさせることが出来る。numpyなどで多用。

### 数値型のエミュレーション
  数値演算子、+ - * / をインスタンスに直接使用させることが出来る各メソッドが以下

object.\_\_add\_\_(self, other)
object.\_\_sub\_\_(self, other)
object.\_\_mul\_\_(self, other)
object.\_\_matmul\_\_(self, other)¶
object.\_\_truediv\_\_(self, other)
object.\_\_floordiv\_\_(self, other)
object.\_\_mod\_\_(self, other)
object.\_\_divmod\_\_(self, other)
object.\_\_pow\_\_(self, other[, modulo])
object.\_\_lshift\_\_(self, other)
object.\_\_rshift\_\_(self, other)
object.\_\_and\_\_(self, other)
object.\_\_xor\_\_(self, other)
object.\_\_or\_\_(self, other)

その他いろいろ。
やはり、numpyなどで多用。

http://docs.python.jp/3/reference/datamodel.html


  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
MDwiki
======

See http://www.mdwiki.info/ for more documentation and details.
## 録音

[サンプル](http://www.gcgate.jp/engineerblog/demo/gum2wav/)
[サンプルの解説](http://www.gcgate.jp/engineerblog/2014/03/28/874/)
[Recorderjs](https://github.com/mattdiamond/Recorderjs)
[recorder.js](recorder.js)
[recorderWorker.js](recorderWorker.js)

* githubにあるrecorderJSがとても使いやすそう
* MITライセンス copyrightとライセンス全文転機であと自由に使用可能。

上記サンプルは、chromeのみで動作確認。
firefoxは途中で録音が途切れる。

マイク録音に至る道
--------

    // オーディオコンテキスト生成
    audioContext = new AudioContext();
    sampleRate = audioContext.sampleRate;  // 使う環境で固定で選べないようす。
                            // 私の環境で44.1kHz
    console.log("sample rate:" + sampleRate);


    // マイクを開く
    navigator.getUserMedia({video: false, audio: true}, function(stream) {
    	var input = audioContext.createMediaStreamSource(stream);

	...
    });
	// inputを使用して録音する

    recorder = new Recorder(input, { workerPath: 'js/recorderjs/recorderWorker.js' });

    recorder.record(); // recorderの内部に音声データが蓄積される。

    recorder.stop(); // 蓄積終了

    recorder.exportWAV(...


Web Workerについて
--------
 * recorder.js/recorderWorker.jsで使用されている HTML5のWeb Workerオブジェクトについて

    
    worker = new Woker(... /* jsファイルurl */)

でスレッドのようなワーカを作成することがHTML5で可能になった。

[Web Workerの基本](http://www.html5rocks.com/ja/tutorials/workers/basics/)

Web Workerに読み込ませるjsでは、少なくとも、

    this.onmessage = function(e) {
	    // e.data に、postMessageで渡したユーザデータ格納される
    };
    あるいは、
    addEventListener('message', function(e) { ... }

というメッセージを処理する関数onmessageの設定/messageイベントリスナの設定が必要。
workerのjsファイルの中では、thisは常に、Web Workerのインスタンスを指す

ワーカを使用する側では,

    worker.postMessage(.../* ユーザデータ */);

でメッセージパッシングを行なう。

実際の録音処理
------------
このへんはrecordjsがうまくやってくれる。と思う。

    	// input = audioContext.createMediaStreamSource(stream);
        var node = audioContext.createScriptProcessor(audioContext, bufferLen, 2, 2);
        input.connect(node);
        node.onaudioprocess = function(e) {
            // e.inputBuffer.getChannelData(0)  の音声データを蓄積するなりなんなりする。
        };


録音されたデータをサーバに送る方法
----------------
[送り方サンプル](http://stackoverflow.com/questions/13333378/how-can-javascript-upload-a-blob)

同様の方法で、ローカルファイルを読み込んでファイルを送ることも可能。

Buffer -> Blob -> FormData
File -> FormData

FormDataオブジェクトを生成さえすれば、xmlHttpRequest level2を使用してサーバに送りつけることが簡単に出来る。
はず。

[Blobのインターフェース](https://developer.mozilla.org/ja/docs/Web/API/Blob)
[FormDataのインターフェース](https://developer.mozilla.org/ja/docs/Web/API/Blob)
SandBox Heading みだし
=======
[gimmick: math]()

SubHeading 副見出し
----------
### 引用記法
引用したい行に4つ空白

    #include <stdio.h>

    int main(void) {
        return printf("Hello World!\n");
    }

インラインでコードを埋めこむ場合は、backquoteで囲う。

これは、`引用されたコード` です。

あるいは、`>`で段落を開始する。

> このテキストは、HTMLのblockquote要素に囲まれます。
blockquote要素はreflowableです。テキストを好きなように
改行することができます。改行したとしても、変換後はひとつの
blockquote要素として扱われます。

空行で終了


###強調

#### アスタリスクで囲う。(イタリック体になる)


    *強調1*
*強調1*

#### 二つのアンダーバーで囲う。(太字になる)


    __強調2__
__強調2__


### Alert

    Warning! 警告です！
と書くと以下のように見える。色が変わります。

  Warning! 警告です！

他に

  * Note
  * Hint

が使用出来るようです。

  Note: 注意事項

  Hint: 人生のヒント

### MathJax

    $$ x = \frac{-b \pm \sqrt{b^2 - 4ac}}{2a} $$

  $$ x = \frac{-b \pm \sqrt{b^2 - 4ac}}{2a} $$

  ライン中に埋め込む場合は、`\\(` と `\\)` で囲む。

    Diameter \\( d \\) of a circle given area \\( A \\) can by obtained via \\(d=\sqrt{\frac{4A}{\pi}}\\)

  Diameter \\( d \\) of a circle given area \\( A \\) can by obtained via \\(d=\sqrt{\frac{4A}{\pi}}\\)


  ねこ大好き
  ![](http://placekitten.com/200/137)

Spcectrogram.js
=======

Spectrogram.jsとは
----------

  githubに置いてある音声データを周波数分解して視覚化してくれるあれ。
  ファイルをajaxでリモートから取得したものを表示する機能しかないので、そのままでは使用出来ない。

大体のしくみ
------------

  1. ファイル名(url) ->
  1. ajaxのget ->
  1. AudioContext::decodeAudioData()にファイル取得のレスポンスデータを食わせる ->
  1. AudioBuffer型のデータが生成される -> BufferSourceに変換 ->
  1. analyzer(ブラウザでHTML5標準で準備されている)に食わせる ->
  1. 時間ごとの周波数値配列 ->
  1. canvasに描画。(座標変換と軸の描写にd3jsを使用)

  参考情報
  https://developer.mozilla.org/ja/docs/Web/API/AudioContext/createBuffer

これからやること
-------------
  recordjsは録音したデータを単なるfloat配列で保持し、そのままwavファイルに出力している。
  そのままでは相互にデータを渡すことが出来ない。
 
  * recordjsをラップして生データからAudioBufferに変換して、録音データも読める口を作る。
   * -> var ab = AudioContext.createBuffer(チャネル数、フレームカウント、サンプルレート) 
   * -> var byteBuffer = ab.getChannelData(チャネル番号)
   * -> byteBufferに録音データをコピー
  * ローカルファイルを読み込んで渡せる口も作る。
   * -> ajax での取得に加えて、HTML5 File APIを使用した口を設ける。
  * y軸がlinearなので、logに変更する。
  * ファイル/データが読み込まれた状態から描画を始めているので、
   * 軸とか枠とかを予め描画するように変更
  * ファイル/データを読み込んだ後にanalyseボタンを押さないと、周波数解析が始まらないので、
   * 読み込み後に自動で解析を行うように修正
  * 可能であるならば、recordjsの録音時に、onaudioprocess に Spectrogramjs::processを渡してリアルタイムで周波数を取得する。
-------
  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
Heading
=======

SubHeading
----------

  * list item 1
  * list item 2

  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
Vim
=======

画面分割
----------

  * C-w S  / :sp
    横に分割
  * C-w v /  :vsp
    縦に分割

  * :sp ファイル名 
    横に分割して分割したバッファでファイルを開く
  * :vsp ファイル名 
    縦に分割して分割したバッファでファイルを開く

画面分割の変更
----------
  * C-w J/K/H/L
  現在のウィンドウを下(J)、上(K) 左(H) 右(L)に 移動する。
  分割の仕方も変わる。

  * C-w +\/- 
    縦幅を小さくor大きくする。
  * C-w <\/> 
    横幅を小さくor大きくする。

  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
JSで音声データ再生
=======

audioタグから再生する。
-------

以下のようなhtmlを書く。

    <audio src="sample/sample.ogg" controls>
    <p>音声を再生するには、audioタグをサポートしたブラウザが必要です。</p>
    </audio> 

-------
以下の操作が可能で、

| 操作        | 説明|
|:----------|:-----------------------------------------|
|load() |メディアリソースを読み込む|
|play() |再生する|
|pause() |再生を一時停止する|
|canPlayType(MIMEタイプ) |そのMIMEタイプが再生できる環境かどうかを判定する|

以下のようなイベントが利用出来る。

| event        | 説明|
|:----------|:-----------------------------------------|
|loadstart   |メディアデータの読み込みを開始した時|
|progress    |メディアデータの読み込み中の時|
|suspend |メディアリソース全体は読み込めていないが、読み込みを一時休止している時|
|abort   |メディアリソースの読み込みが完了する前に、エラーが原因ではなく読み込みを中断した時|
|error   |メディアデータの読み込み中にエラーが発生した時|
|emptied |読み込みエラーなどの理由で、読み込みデータが空となった時|
|stalled |メディアデータを読み込もうとしているが、予期しない理由で読み込めない時|
|loadedmetadata  |メタデータの読み込みが完了して、メディアリソースの長さと大きさが決まってテキストトラックの準備が出来た時|
|loadeddata  |メディアデータを現在の再生位置で描画できる状態になった初回の時|
|canplay |メディアデータの再生を再開することができるが、 いま再生を再開すれば、現在の再生レートで最後まで再生できず、途中でバッファリングのために停止すると推定される時|
|canplaythrough  |いま再生を再開すれば、現在の再生レートで最後まで再生できて、途中でバッファリングのために停止することはないと推定される時|
|playing |一時停止した後、または、メディアデータの不足で遅延した後で、再生を再開する準備ができた時|
|waiting |次のフレームが利用できないため再生停止しているが、やがてそのフレームが利用できるようになるのを待っている時|
|seeking |シーク（再生位置への移動）中の時|
|seeked  |シーク（再生位置への移動）が完了した時|
|ended   |メディアリソースの末尾に達して、再生が停止した時|
|durationchange  |duration属性（メディアリソースの長さ、再生継続時間）が更新された時|
|timeupdate  |現在の再生位置が変更された時|
|play    |再生中の時|
|pause   |一時停止中の時|
|ratechange  |再生レートが変更された時|
|volumechange    |ボリューム、または、ミュートが変更された時|



AudioBufferから再生する。
-------
### おおまかな流れ。

  1. AudioBufferを作成する。
  1. AudioBufferを AudioContextのcreateBufferSourceで作成されるAudioBufferSourceNodeオブジェクトでラップする。
  1. AudioBufferSourceNodeオブジェクトをaudioContextが持つ出力先に接続する。
  1. AudioBufferSourceNodeオブジェクトのstartメソッドで再生する。

### AudioBufferの作成の仕方。
 * 音声ファイルをデコードする。


    var context = new AudioContext(); // 引数不要
    context.decodeAudioData(byteArrayBufferオブジェクト,
        function(buffer) { // 成功時コールバック
            // このbufferにAudioBufferオブジェクトが格納されている。
        },
        function(error) { // 失敗時コールバック
        });

音声データバイナリ以外何も指定しないが勝手にデコードしてくれるみたい。
サポートしてるファイル形式からファイルの先頭などを見て推測してるのだろうか。

 * 一から作成する。


    var context = new AudioContext(); 
    var audioBuffer = context.createAudioBuffer(チャネル数、全体のサンプル数, サンプルレート);

    // float配列による、音データがある場合はcopyToChannelでコピー出来る。
    audioBuffer.copyToChannel(-1.0 - 1.0の範囲のfloatの配列, チャネル番号, コピー開始オフセット);

    // getChannelDataで、audioBufferの各チャネルの生配列にアクセス出来るので、これを使って書き込む方法もあり。
    var nowBuffering = audioBuffer.getChannelData(0); //
    // なにか書く
    for(i=0;i<length;i++) nowBuffering[i] = Math.random() * 2 - 1;


### 2. AudioBufferを AudioContextのcreateBufferSourceで作成されるAudioBufferSourceNodeオブジェクトでラップする。
 
     var source = context.createBufferSource();
     source.buffer = audioBuffer;

### 3.  AudioBufferSourceNodeオブジェクトをaudioContextが持つ出力先に接続する。

    source.connect(context.destination);

### 4. startで再生する。
    
    source.start(when, offset, duration);  // 
    // when はstart実行後 何秒後に再生を始めるかを指定
    // offset は音声データの何秒時点から再生を開始するか指定。
    // durationは、再生時間です。

  This is a hyperlink to [Google](http://google.com).

  Images are like hyperlinks, but with an exclamation mark in front of them:
  ![](http://placekitten.com/g/250/250)
